//! Final-program bounds used when printing a direct register shift count.
//! Reuse checked SSA bit facts after all display transformations. A register is
//! eligible only when every reachable read is below 64; this includes initial
//! reads, joins and backedges, independently of its rounded C storage width.
use super::*;
use crate::dataflow::known_bits::BitPlan;

pub(super) fn bounded_registers(source: &Program) -> BTreeSet<usize> {
    let mut work = crate::dataflow::value_graph::Work::new();
    if crate::dataflow::value_graph::preflight(source, &mut work).is_none() {
        return BTreeSet::new();
    }
    let mut candidates = BTreeSet::new();
    for ins in source.instructions() {
        let mut pending: Vec<_> = ins.assignments.iter().map(|a| &a.value).collect();
        if let Control::Branch { condition, .. } | Control::Return(condition) = &ins.control {
            pending.push(condition);
        }
        while let Some(e) = pending.pop() {
            if let Expr::Binary(BinaryOp::Shl | BinaryOp::Shr, _, count) = e
                && let Expr::Register(reg) = &**count
            {
                candidates.insert(reg.0);
            }
            pending.extend(e.children().into_iter().flatten());
        }
    }
    if candidates.is_empty() {
        return candidates;
    }
    let Some(plan) = BitPlan::analyze(source) else {
        return BTreeSet::new();
    };
    let mut seen = BTreeSet::new();
    for block in &plan.graph().blocks {
        for point in &block.points {
            for read in &point.reads {
                seen.insert(read.register.0);
                if plan.values()[read.value.0].maximum() > 63 {
                    candidates.remove(&read.register.0);
                }
            }
        }
    }
    candidates.retain(|reg| seen.contains(reg));
    candidates
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::IrInstruction;
    fn r(n: usize) -> Expr {
        Expr::Register(Reg(n))
    }
    fn b(op: BinaryOp, a: Expr, b: Expr) -> Expr {
        Expr::binary(op, a, b)
    }
    fn step(address: u64, value: Option<Expr>, control: Control) -> IrInstruction {
        IrInstruction {
            address,
            size: 1,
            assignments: value
                .into_iter()
                .map(|value| Assignment {
                    destination: Reg(1).into(),
                    value,
                })
                .collect(),
            control,
        }
    }
    fn shifted() -> Control {
        Control::Return(b(BinaryOp::Shl, Expr::Const(1), r(1)))
    }
    fn masked(value: Expr, mask: u64) -> Expr {
        b(BinaryOp::And, value, Expr::Const(mask))
    }
    #[test]
    fn joins_and_backedges_require_all_incoming_counts_below_64() {
        for (mask, bounded) in [(31, true), (63, true), (127, false), (255, false)] {
            let diamond = Program::new(
                0,
                3,
                vec![
                    step(
                        0,
                        None,
                        Control::Branch {
                            condition: r(2),
                            target: 2,
                        },
                    ),
                    step(1, Some(masked(r(0), 63)), Control::Jump(3)),
                    step(2, Some(masked(r(0), mask)), Control::Next),
                    step(3, None, shifted()),
                ],
            )
            .unwrap();
            assert_eq!(bounded_registers(&diamond).contains(&1), bounded);
            let looped = Program::new(
                0,
                3,
                vec![
                    step(0, Some(masked(r(0), 63)), Control::Next),
                    step(
                        1,
                        None,
                        Control::Branch {
                            condition: r(2),
                            target: 3,
                        },
                    ),
                    step(2, None, shifted()),
                    step(
                        3,
                        Some(masked(b(BinaryOp::Add, r(1), Expr::Const(1)), mask)),
                        Control::Jump(1),
                    ),
                ],
            )
            .unwrap();
            assert_eq!(bounded_registers(&looped).contains(&1), bounded);
        }
    }
    #[test]
    fn initial_reads_and_wider_overwrites_keep_the_c_mask() {
        let source = Program::new(
            0,
            3,
            vec![
                IrInstruction {
                    address: 0,
                    size: 1,
                    assignments: vec![Assignment {
                        destination: Reg(2).into(),
                        value: b(BinaryOp::Shr, r(0), r(1)),
                    }],
                    control: Control::Next,
                },
                step(1, Some(masked(r(0), 63)), shifted()),
            ],
        )
        .unwrap();
        assert!(!bounded_registers(&source).contains(&1));
        let source = Program::new(
            0,
            3,
            vec![
                step(0, Some(masked(r(0), 63)), Control::Next),
                step(1, Some(r(2)), shifted()),
            ],
        )
        .unwrap();
        assert!(!bounded_registers(&source).contains(&1));
    }
}
