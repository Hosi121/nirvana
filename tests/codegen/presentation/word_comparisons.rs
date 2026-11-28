use super::*;
use nirvana::ir::UnaryOp;

fn clips(value: Expr, width: Width) -> [Expr; 3] {
    [
        b(B::And, value.clone(), c(width.mask())),
        b(B::And, c(width.mask()), value.clone()),
        Expr::unary(UnaryOp::Extract { start: 0, width }, value),
    ]
}

#[test]
fn word_zero_flags_restore_comparisons_only_after_real_operand_projection() {
    for width in [Width::U8, Width::U16, Width::U32, Width::U64] {
        for difference in clips(b(B::Sub, r(0), r(1)), width) {
            for op in [B::Eq, B::Ne] {
                for (a, b_width) in [
                    (width, width),
                    (width, Width::U64),
                    (Width::U64, width),
                    (Width::U64, Width::U64),
                ] {
                    check(&b(op, difference.clone(), c(0)), [a, b_width, Width::U64]);
                }
            }
        }
        for difference in clips(b(B::Sub, r(0), c(6)), width) {
            for op in [B::Eq, B::Ne] {
                for source in [
                    b(op, difference.clone(), c(0)),
                    b(op, c(0), difference.clone()),
                ] {
                    let widths = [width, Width::U64, Width::U64];
                    assert_eq!(normalize(&source, |_| width), b(op, r(0), c(6)));
                    check(&source, widths);
                    // Full-word values can share a residue while differing at
                    // the full comparison width; retain those real clips.
                    check(&source, [Width::U64; 3]);
                    if width != Width::U64 {
                        let wide = normalize(&source, |_| Width::U64);
                        let input = [width.mask() + 7, 0, 0];
                        assert_eq!(
                            program(wide.clone()).execute(&input, 1),
                            program(source.clone()).execute(&input, 1)
                        );
                        assert_ne!(wide, b(op, r(0), c(6)));
                    }
                }
            }
            let condition = b(
                B::Xor,
                b(B::Or, b(B::Ult, r(0), c(6)), b(B::Eq, difference, c(0))),
                c(1),
            );
            assert_eq!(normalize(&condition, |_| width), b(B::Ult, c(6), r(0)));
            check(&condition, [width, Width::U64, Width::U64]);
        }
    }
}

#[test]
fn modular_equalities_keep_mask_holes_lazy_reads_and_the_first_fault() {
    let holed = b(B::Eq, b(B::And, b(B::Sub, r(0), r(1)), c(0xf0)), c(0));
    assert_eq!(normalize(&holed, |_| Width::U8), holed);
    let input = [16, 1, 0];
    assert_eq!(program(holed.clone()).execute(&input, 1).unwrap().value, 1);
    assert_eq!(
        program(b(B::Eq, b(B::And, r(0), c(0xf0)), b(B::And, r(1), c(0xf0))))
            .execute(&input, 1)
            .unwrap()
            .value,
        0
    );
    check(&holed, [Width::U8; 3]);
    for width in [Width::U8, Width::U16, Width::U32] {
        let b_value = load(b(B::Add, r(2), c(1)), Width::U64);
        let guard = nirvana::ir::MemoryCheck::new(
            nirvana::ir::AccessSize::new(16).unwrap(),
            16,
            nirvana::ir::AccessKind::Read,
        )
        .unwrap();
        for a in [
            Expr::select(r(0), load(r(2), Width::U64), c(6)),
            Expr::check_memory(r(2), guard),
        ] {
            for difference in clips(b(B::Sub, a.clone(), b_value.clone()), width) {
                for op in [B::Eq, B::Ne] {
                    check(&b(op, difference.clone(), c(0)), [Width::U64; 3]);
                }
            }
        }
    }
}
