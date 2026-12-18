//! Interpret the proposed C scopes backwards, independent of the planner's
//! block offsets, predecessor tests and choice of layout. Every implicit
//! successor must still reach the same original PC, even on interior entry.
use super::*;
use crate::control_flow::cfg::Target;

enum Frame {
    Loop(BlockId, Option<BlockId>),
    If(Option<BlockId>),
}

pub(super) fn valid<'a>(
    function: &FunctionPlan,
    items: &[Item],
    flow: &impl Fn(BlockId) -> BlockFlow<'a>,
) -> bool {
    at_cuts(function, items, flow, &BTreeSet::new())
}

// Also check a partition into independent pieces. Each cut erases
// the implicit continuation and must be outside every loop and if.
pub(super) fn at_cuts<'a>(
    function: &FunctionPlan,
    items: &[Item],
    flow: &impl Fn(BlockId) -> BlockFlow<'a>,
    cuts: &BTreeSet<usize>,
) -> bool {
    let shape = &function.shape;
    let cfg = shape.cfg();
    let mut seen = BTreeSet::new();
    let mut stack = Vec::new();
    let mut next = None;
    for (index, item) in items.iter().copied().enumerate().rev() {
        if cuts.contains(&(index + 1)) {
            if !stack.is_empty() {
                return false;
            }
            next = None;
        }
        match item {
            Item::EndLoop(id) => {
                stack.push(Frame::Loop(id, next));
                next = Some(id);
            }
            Item::Loop(id) => {
                if !matches!(stack.pop(), Some(Frame::Loop(h, _)) if h == id && next == Some(h)) {
                    return false;
                }
            }
            Item::EndIf => stack.push(Frame::If(next)),
            Item::Block(id, arm) => {
                if !seen.insert(id) {
                    return false;
                }
                let block = cfg.block(id);
                let f = flow(id);
                if let Some(invert) = arm {
                    let Some(Frame::If(skip)) = stack.pop() else {
                        return false;
                    };
                    let last = &shape.instructions()[block.instructions.end - 1];
                    let Control::Branch { target, condition } = &last.control else {
                        return false;
                    };
                    let (yes, no) = if invert { (skip, next) } else { (next, skip) };
                    if condition.uses_memory()
                        || f.local
                            .is_some_and(|p| p.register_steps.contains(&last.address))
                        || yes.is_none()
                        || no.is_none()
                        || yes != cfg.block_at(*target)
                        || no != cfg.block_at(block.end)
                    {
                        return false;
                    }
                } else {
                    let enclosing = stack.iter().rev().find_map(|scope| match scope {
                        Frame::Loop(header, exit) => Some((*header, *exit)),
                        Frame::If(_) => None,
                    });
                    for edge in &block.successors {
                        let Target::Block(to) = edge.target else {
                            return false;
                        };
                        let actual = match f.transfer(cfg.block(to).start) {
                            Ok(Transfer::Goto(label)) => Some(label),
                            Ok(Transfer::Fallthrough) => next,
                            Ok(Transfer::Break) => enclosing.and_then(|(_, exit)| exit),
                            Ok(Transfer::Continue) => enclosing.map(|(header, _)| header),
                            Err(_) => return false,
                        };
                        if actual != Some(to) {
                            return false;
                        }
                    }
                }
                next = Some(id);
            }
        }
    }
    stack.is_empty() && next == Some(cfg.entry()) && seen.len() == cfg.blocks().len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{
        ir::{IrInstruction, Program},
        module_ir::Function,
    };

    #[test]
    fn misplaced_step_wrong_polarity_and_wrong_continuation_are_rejected() {
        let shape = Program::new(
            0,
            1,
            [
                Control::Branch {
                    condition: Expr::Const(1),
                    target: 3,
                },
                Control::Next,
                Control::Jump(4),
                Control::Jump(2),
                Control::Return(Expr::Const(0)),
            ]
            .into_iter()
            .enumerate()
            .map(|(pc, control)| IrInstruction {
                address: pc as u64,
                size: 1,
                assignments: vec![],
                control,
            })
            .collect(),
        )
        .unwrap();
        let function = FunctionPlan {
            shape,
            function: Function {
                name: "entry".into(),
                address: 0,
                size: 5,
            },
            c_name: "entry".into(),
            structured: None,
            fallback_reason: None,
            sites: vec![],
            resumes: BTreeMap::new(),
            reentry_evidence: None,
        };
        let notes = writeback::Notes::default();
        let flow = |from| BlockFlow {
            notes: &notes,
            function: &function,
            loops: None,
            from,
            local: None,
        };
        let at = |pc| function.shape.cfg().block_at(pc).unwrap();
        let block = |pc| Item::Block(at(pc), None);
        let good = [
            Item::Block(at(0), Some(false)),
            block(3),
            Item::EndIf,
            block(1),
            block(2),
            block(4),
        ];
        let check = |items: &[Item]| valid(&function, items, &flow);
        assert!(check(&good));
        // Reject cuts inside a scope, at the skip destination, or across
        // the implicit fallthrough from block 1. Block 2 jumps explicitly.
        let cut = |end| at_cuts(&function, &good, &flow, &BTreeSet::from([end]));
        for i in 1..=4 {
            assert!(!cut(i));
        }
        assert!(cut(5));
        assert!(cut(good.len()));
        let mut wrong = good;
        wrong[0] = Item::Block(at(0), Some(true));
        assert!(!check(&wrong));
        for (a, b) in [(1, 3), (2, 3), (3, 4), (4, 5)] {
            let mut wrong = good;
            wrong.swap(a, b);
            assert!(!check(&wrong));
        }
        assert!(!check(&good[..5]));
        assert!(!check(&[good.as_slice(), &[block(4)]].concat()));
    }
}
