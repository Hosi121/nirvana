//! Share repeated unsigned projections of immutable source values.
use super::*;
use crate::dataflow::value_graph::ValueNode;
use crate::model::ir::BinaryOp;

fn mask(value: u64) -> bool {
    value >= 3 && value != u64::MAX && value & value.wrapping_add(1) == 0
}

fn syntax(value: &Expr) -> bool {
    matches!(value, Expr::Binary(BinaryOp::And,a,b)
        if matches!(&**a,Expr::Const(n)if mask(*n)) || matches!(&**b,Expr::Const(n)if mask(*n)))
}

// An already recovered rotate/bit operation is a better semantic unit than
// sharing its implementation's shift counts. Keep those kernels intact even
// when the same count is captured elsewhere in this block.
pub(super) fn protected(value: &Expr) -> bool {
    crate::transform::bit_expr::recognize(value).is_some()
        || crate::transform::narrow_rotate::recognize_masked(value).is_some()
}

pub(super) fn has_kernel(source: &Program) -> bool {
    source.instructions().iter().any(|i| {
        let mut pending: Vec<_> = i.assignments.iter().map(|a| &a.value).collect();
        if let Control::Branch { condition, .. } | Control::Return(condition) = &i.control {
            pending.push(condition);
        }
        while let Some(e) = pending.pop() {
            if syntax(e)
                || matches!(e, Expr::Binary(BinaryOp::Shl | BinaryOp::Shr | BinaryOp::AShr, _, count) if !matches!(**count, Expr::Const(_)))
            {
                return true;
            }
            pending.extend(e.children().into_iter().flatten());
        }
        false
    })
}

pub(super) fn is_value(block: &BlockValues, id: ValueId) -> bool {
    let Some(ValueNode::Binary(BinaryOp::And, a, b)) = block.node(id) else {
        return false;
    };
    [(a, b), (b, a)].into_iter().any(|(number, value)| {
        matches!(block.node(number),Some(ValueNode::Constant(n))if mask(n))
            && !matches!(block.node(value), Some(ValueNode::Constant(_)))
    })
}

fn earliest(block: &BlockValues, id: ValueId, first: Point, work: &mut Work) -> Option<Point> {
    let mut point = Point {
        instruction: block.start(),
        assignment: 0,
    };
    let mut pending = vec![id];
    let mut seen = BTreeSet::new();
    while let Some(id) = pending.pop() {
        work.spend(1)?;
        if !seen.insert(id) {
            continue;
        }
        match block.node(id)? {
            ValueNode::CapturedLoad(_) => {
                let origin = block.origin(id)?;
                let after = Point {
                    instruction: origin.instruction,
                    assignment: origin.assignment.checked_add(1)?,
                };
                if block.order(after)? > block.order(point)? {
                    point = after;
                }
            }
            ValueNode::Unary(_, a) => pending.push(a),
            ValueNode::Binary(_, a, b) => pending.extend([a, b]),
            ValueNode::Select(c, t, n) => pending.extend([c, t, n]),
            ValueNode::Initial(_) | ValueNode::Constant(_) => {}
        }
    }
    (block.order(point)? <= block.order(first)?).then_some(point)
}

pub(super) fn collect(
    source: &Program,
    graph: &ValueGraph,
    work: &mut Work,
) -> Option<Vec<Capture>> {
    let mut occurrences = BTreeMap::<(u64, ValueId), (Point, usize)>::new();
    for instruction in source.instructions() {
        let Some(block) = block_at(source, graph, instruction.address) else {
            continue;
        };
        let mut expressions: Vec<_> = instruction
            .assignments
            .iter()
            .enumerate()
            .map(|(assignment, a)| {
                (
                    Point {
                        instruction: instruction.address,
                        assignment,
                    },
                    &a.value,
                )
            })
            .collect();
        if let Control::Branch { condition, .. } | Control::Return(condition) = &instruction.control
        {
            expressions.push((
                Point {
                    instruction: instruction.address,
                    assignment: instruction.assignments.len(),
                },
                condition,
            ));
        }
        for (point, value) in expressions {
            let mut pending = vec![value];
            while let Some(value) = pending.pop() {
                work.spend(1)?;
                if protected(value) {
                    continue;
                }
                if syntax(value)
                    && value_graph::pure(value, work)?
                    && let Some(id) = block.value_of(value, point, work)?
                    && is_value(block, id)
                {
                    let entry = occurrences.entry((block.start(), id)).or_insert((point, 0));
                    entry.1 = entry.1.checked_add(1)?;
                    if occurrences.len() > MAX_CAPTURES {
                        return None;
                    }
                }
                pending.extend(value.children().into_iter().flatten());
            }
        }
    }
    let mut captures = Vec::new();
    for ((start, id), (first, count)) in occurrences {
        work.spend(1)?;
        if count < 2 {
            continue;
        }
        let block = graph.block(start)?;
        let before = earliest(block, id, first, work).unwrap_or(first);
        let mut selected = None;
        for point in [before, first] {
            if let Some(expression) =
                value::snapshot(block, id, point, source.register_count(), work)
            {
                selected = Some((point, expression));
                break;
            }
        }
        let Some((point, expression)) = selected else {
            continue;
        };
        captures.push(Capture {
            block: start,
            value: id,
            point,
            storage: fresh(source, &captures)?,
            proof: Proof::Projection(expression),
        });
    }
    // Optional snapshot unavailability may be skipped; exhaustion must decline
    // the whole pass even when the final failed snapshot was the last candidate.
    work.spend(1)?;
    captures.sort_by_key(|c| (c.point, c.storage.0));
    (!captures.is_empty()).then_some(captures)
}
