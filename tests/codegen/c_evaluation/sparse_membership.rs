//! Sparse membership syntax retains count masking, Boolean promotion and effects.
use super::*;

#[test]
fn sparse_membership_views_keep_modulo_counts_promotions_and_eager_faults() {
    let counts: Vec<_> = (0..130)
        .chain([u64::MAX, 1u64 << 63, u64::MAX - 63])
        .collect();
    let inputs: Vec<_> = [0x1000, 0x1001, 0x100e, 0x100f, 0x1010, u64::MAX]
        .into_iter()
        .flat_map(|address| counts.iter().map(move |&count| [address, count]))
        .collect();
    let mut saw_membership = false;
    for bitmap in [9, 1 | (1u64 << 63), 1 | (1u64 << 31) | (1u64 << 63)] {
        for bounded in [false, true] {
            let index = if bounded { r(2) } else { r(1) };
            let membership = b(BinaryOp::And, b(BinaryOp::Shr, c(bitmap), index), c(1));
            let mut prefix = vec![
                store(c(0x100f), Width::U8, c(0xaa)),
                store(c(0x1000), Width::U8, c(0)),
            ];
            if bounded {
                prefix.push(Assignment {
                    destination: Reg(2).into(),
                    value: b(BinaryOp::And, r(1), c(63)),
                });
            }
            let wide = b(
                BinaryOp::Xor,
                b(
                    BinaryOp::Xor,
                    b(BinaryOp::Shl, membership.clone(), c(63)),
                    b(BinaryOp::Mul, membership.clone(), c(u64::MAX)),
                ),
                b(BinaryOp::Xor, membership.clone(), c(u64::MAX)),
            );
            let condition = b(
                BinaryOp::And,
                membership.clone(),
                b(BinaryOp::Ne, Expr::load(r(0), Width::U8), c(0)),
            );
            let program = Program::new(
                0,
                3,
                vec![
                    instruction(
                        0,
                        prefix,
                        Control::Branch {
                            condition,
                            target: 2,
                        },
                    ),
                    instruction(
                        1,
                        vec![store(c(0x100e), Width::U8, c(0x31))],
                        Control::Return(b(
                            BinaryOp::Xor,
                            wide.clone(),
                            Expr::select(membership.clone(), Expr::load(r(0), Width::U8), c(7)),
                        )),
                    ),
                    instruction(
                        2,
                        vec![store(c(0x100e), Width::U8, c(0x73))],
                        Control::Return(b(
                            BinaryOp::Add,
                            wide,
                            Expr::select(
                                membership,
                                Expr::load(b(BinaryOp::Add, r(0), c(1)), Width::U8),
                                c(11),
                            ),
                        )),
                    ),
                ],
            )
            .unwrap();
            let output = emit_readable_c_with_options(
                &program,
                ReadableOptions {
                    coalesce_locals: true,
                    ..ReadableOptions::default()
                },
            )
            .unwrap();
            saw_membership |= output.code.contains(" || ") && output.code.contains(" == 63");
            compare(&program, &inputs);
        }
    }
    assert!(
        saw_membership,
        "the integration cases must exercise the new expression view"
    );
}
