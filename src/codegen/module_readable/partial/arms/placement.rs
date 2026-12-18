//! Move a complete, independently terminating stretch under an existing
//! key/target guard. All original step labels stay with their instructions,
//! so direct edges and instruction-budget reentry still name the same PCs.
use super::*;
use crate::control_flow::cfg::Target;
use std::ops::Range;

const MAX_ITEMS: usize = 4096;
const MAX_BODY_BYTES: usize = 2 << 20;
const MAX_ADDED_BYTES: usize = 128 << 10;

// A top-level block with explicit transfers on every edge is a candidate
// cut. The independent backwards walk will also check the loop exits,
// skipped arms and all fallthroughs in the partition that we actually use.
fn cuts<'a>(items: &[Item], flow: &impl Fn(BlockId) -> BlockFlow<'a>) -> Option<Vec<usize>> {
    let mut depth = 0usize;
    let mut ends = Vec::new();
    for (i, &item) in items.iter().enumerate() {
        match item {
            Item::Loop(_) | Item::Block(_, Some(_)) => depth += 1,
            Item::EndLoop(_) | Item::EndIf => depth = depth.checked_sub(1)?,
            Item::Block(id, None) if depth == 0 => {
                let f = flow(id);
                let cfg = f.function.shape.cfg();
                let closed = cfg.block(id).successors.iter().all(|edge| {
                    let Target::Block(dst) = edge.target else {
                        return false;
                    };
                    let edge = f.transfer(cfg.block(dst).start);
                    matches!(edge, Ok(Transfer::Goto(label)) if label == dst)
                });
                if closed {
                    ends.push(i + 1);
                }
            }
            Item::Block(..) => {}
        }
    }
    (depth == 0).then_some(ends)
}

fn candidate(function: &FunctionPlan, stretch: &[Item]) -> Option<u64> {
    let Item::Block(first, _) = *stretch.first()? else {
        return None;
    };
    let cfg = function.shape.cfg();
    let mut members = BTreeSet::new();
    let mut steps = 0;
    for &item in stretch {
        if let Item::Block(id, _) = item {
            steps += cfg.block(id).instructions.len();
            members.insert(id);
        }
    }
    // Keep long paths and heavily shared continuations (such as result
    // setters or writebacks) at function scope.
    if steps > MAX_STEPS
        || members.len() > MAX_BLOCKS
        || members.contains(&cfg.entry())
        || members.iter().any(|&id| {
            cfg.block(id)
                .predecessors
                .iter()
                .filter(|p| !members.contains(*p))
                .nth(1)
                .is_some()
        })
    {
        return None;
    }
    let head = cfg.block(first);
    let pc = head.start;
    let site = function.sites.get(head.instructions.start)?;
    (site.address == pc && function.resumes.get(&pc) == Some(&site.label)).then_some(pc)
}

struct Move<'a> {
    case: &'a selectors::Case,
    body: Range<usize>,
}

fn emit(code: &str, start: usize, moves: &[Move<'_>]) -> Option<String> {
    let mut edits = Vec::with_capacity(moves.len() * 2);
    for m in moves {
        edits.push((m.case.range.clone(), Some(m)));
        edits.push((m.body.clone(), None));
    }
    edits.sort_unstable_by_key(|(r, _)| r.start);
    let original = code.len().checked_sub(start)?;
    let mut output = String::with_capacity(original);
    let mut from = start;
    for (range, movement) in edits {
        // Disjoint insertions and removals. Never move a dispatch guard
        // itself, or place a second copy of the same step in another arm.
        if range.is_empty() || range.end > code.len() {
            return None;
        }
        output.push_str(code.get(from..range.start)?);
        from = range.end;
        if let Some(m) = movement {
            let target = m.case.target;
            let indent = m.case.indent;
            line(
                &mut output,
                indent,
                &format!("if (nv_target != UINT64_C({target:#x})) break;"),
            );
            // Original top-level steps already have one level of indentation.
            let padding = "    ".repeat(indent.checked_sub(1)?);
            for l in code.get(m.body.clone())?.split_inclusive('\n') {
                output.push_str(&padding);
                output.push_str(l);
                if output.len() > original + MAX_ADDED_BYTES {
                    return None;
                }
            }
        }
    }
    output.push_str(code.get(from..)?);
    (output.len() <= original + MAX_ADDED_BYTES).then_some(output)
}

pub(in crate::codegen::module_readable::partial) fn place<'a>(
    function: &FunctionPlan,
    flow: &impl Fn(BlockId) -> BlockFlow<'a>,
    items: &[Item],
    offsets: &[usize],
    cases: &[selectors::Case],
    code: &str,
) -> Option<String> {
    let start = *offsets.first()?;
    if cases.len() < 2
        || items.len() > MAX_ITEMS
        || code.len().checked_sub(start)? > MAX_BODY_BYTES
        || offsets.len() != items.len() + 1
        || offsets.last() != Some(&code.len())
    {
        return None;
    }
    let mut targets = BTreeMap::new();
    for case in cases {
        if case.indent <= 6 {
            targets.entry(case.target).or_insert(case);
        }
    }
    let mut selected = BTreeSet::new();
    let mut moves = Vec::new();
    for pair in cuts(items, flow)?.windows(2) {
        let (a, b) = (pair[0], pair[1]);
        let Some(pc) = candidate(function, &items[a..b]) else {
            continue;
        };
        let Some(case) = targets.remove(&pc) else {
            continue;
        };
        let body = offsets[a]..offsets[b];
        if cases.iter().any(|other| body.contains(&other.range.start)) {
            continue;
        }
        selected.extend([a, b]);
        moves.push(Move { case, body });
    }
    if moves.len() < 2 || !check::at_cuts(function, items, flow, &selected) {
        return None;
    }
    emit(code, start, &moves)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::module_outline::StepSite;
    use crate::model::{
        ir::{IrInstruction, Program},
        module_ir::Function,
    };

    fn fixture(controls: Vec<Control>) -> FunctionPlan {
        let size = controls.len();
        let shape = Program::new(
            0,
            1,
            controls
                .into_iter()
                .enumerate()
                .map(|(i, control)| IrInstruction {
                    address: i as u64,
                    size: 1,
                    assignments: vec![],
                    control,
                })
                .collect(),
        )
        .unwrap();
        let sites: Vec<_> = (0..size)
            .map(|label| StepSite {
                label,
                address: label as u64,
            })
            .collect();
        FunctionPlan {
            shape,
            function: Function {
                name: "entry".into(),
                address: 0,
                size: size as u64,
            },
            c_name: "entry".into(),
            structured: None,
            fallback_reason: None,
            resumes: sites.iter().map(|s| (s.address, s.label)).collect(),
            sites,
            reentry_evidence: None,
        }
    }

    #[test]
    fn place_entire_terminating_pieces_once_and_preserve_intervening_steps() {
        let mut f = fixture(vec![Control::Return(Expr::Const(0)); 4]);
        let items: Vec<_> = f
            .shape
            .cfg()
            .blocks()
            .iter()
            .map(|b| Item::Block(b.id, None))
            .collect();
        let code = "pAB\n    one\n    two\n    end\n";
        let offsets = [1, 4, 12, 20, 28];
        let mut cases = [
            selectors::Case {
                target: 2,
                indent: 2,
                range: 1..2,
            },
            selectors::Case {
                target: 1,
                indent: 2,
                range: 2..3,
            },
        ];
        let render = |function: &FunctionPlan, cases: &[selectors::Case]| {
            let notes = writeback::Notes::default();
            let flow = |from| BlockFlow {
                notes: &notes,
                function,
                loops: None,
                from,
                local: None,
            };
            place(function, &flow, &items, &offsets, cases, code)
        };
        assert_eq!(
            render(&f, &cases).unwrap(),
            "        if (nv_target != UINT64_C(0x2)) break;\n        two\n        if (nv_target != UINT64_C(0x1)) break;\n        one\n\n    end\n"
        );
        cases[1].range = 1..3;
        assert!(render(&f, &cases).is_none());
        cases[1].range = 4..5;
        assert!(render(&f, &cases).is_none());
        cases[1].range = 2..3;
        cases[1].indent = 7;
        assert!(render(&f, &cases).is_none());
        cases[1].indent = 2;
        cases[1].target = 2;
        assert!(render(&f, &cases).is_none());
        cases[1].target = 1;
        f.resumes.insert(2, 1);
        assert!(render(&f, &cases).is_none());
    }

    #[test]
    fn keep_entry_and_shared_writebacks_at_function_scope() {
        let f = fixture(vec![
            Control::Jump(2),
            Control::Jump(2),
            Control::Return(Expr::Const(0)),
        ]);
        let item = |pc| Item::Block(f.shape.cfg().block_at(pc).unwrap(), None);
        assert_eq!(candidate(&f, &[item(0)]), None);
        assert_eq!(candidate(&f, &[item(1)]), Some(1));
        assert_eq!(candidate(&f, &[item(2)]), None);
        assert_eq!(candidate(&f, &[item(1), item(2)]), Some(1));
    }
}
