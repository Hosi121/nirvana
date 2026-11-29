//! Eager Boolean operators retain ordered reads and lazy memory arms.
use super::*;

#[test]
fn boolean_truth_views_keep_eager_operands_lazy_arms_and_first_faults() {
    let inputs: Vec<_> = [0x1000, 0x1001, 0x1008, 0x100f, 0x1010, 0xffff, u64::MAX]
        .into_iter()
        .flat_map(|address| [0, 1, u64::MAX].map(|condition| [address, condition]))
        .collect();
    for op in [BinaryOp::And, BinaryOp::Or, BinaryOp::Xor] {
        for outer in [BinaryOp::Eq, BinaryOp::Ne] {
            for reversed in [false, true] {
                let a = b(BinaryOp::And, Expr::load(r(0), Width::U8), c(1));
                let z = b(
                    BinaryOp::Ne,
                    Expr::select(
                        r(1),
                        Expr::load(c(0x1008), Width::U8),
                        Expr::load(c(u64::MAX), Width::U8),
                    ),
                    c(0),
                );
                let payload = b(op, a, z);
                let inverse = if reversed {
                    b(BinaryOp::Xor, c(1), payload)
                } else {
                    b(BinaryOp::Xor, payload, c(1))
                };
                let condition = if reversed {
                    b(outer, c(0), inverse)
                } else {
                    b(outer, inverse, c(0))
                };
                let program = Program::new(
                    0,
                    2,
                    vec![
                        instruction(
                            0,
                            vec![store(c(0x100f), Width::U8, c(0xaa))],
                            Control::Branch {
                                condition,
                                target: 2,
                            },
                        ),
                        instruction(
                            1,
                            vec![store(c(0x100e), Width::U8, c(0x31))],
                            Control::Return(c(u64::MAX)),
                        ),
                        instruction(
                            2,
                            vec![store(c(0x100e), Width::U8, c(0x73))],
                            Control::Return(c(1 << 63)),
                        ),
                    ],
                )
                .unwrap();
                // Invalid first operands and invalid lazy second arms carry
                // different fault addresses. A short-circuit rewrite or a
                // changed read order is observable after the prefix store.
                compare(&program, &inputs);
            }
        }
    }
}
