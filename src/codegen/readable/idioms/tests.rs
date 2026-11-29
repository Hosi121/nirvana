
use super::*;
use crate::ir::{Reg, Width};
fn expression(bitmap: u64, index: Expr, reversed: bool) -> Expr {
    let shifted = Expr::binary(B::Shr, Expr::Const(bitmap), index);
    if reversed {
        Expr::binary(B::And, Expr::Const(1), shifted)
    } else {
        Expr::binary(B::And, shifted, Expr::Const(1))
    }
}
#[test]
fn sparse_sets_cover_every_two_and_three_bit_bitmap_without_duplicating_effects() {
    let check = |bitmap: u64| {
        for reversed in [false, true] {
            let original = expression(bitmap, Expr::Register(Reg(0)), reversed);
            let view = sparse_membership(&original).unwrap();
            assert_eq!(view.values.len(), bitmap.count_ones() as usize);
            for index in 0..64u32 {
                assert_eq!(
                    view.values.contains(&u64::from(index)),
                    bitmap.rotate_right(index) & 1 != 0
                );
            }
        }
    };
    for a in 0..64 {
        for b in a + 1..64 {
            check((1u64 << a) | (1u64 << b));
            for c in b + 1..64 {
                check((1u64 << a) | (1u64 << b) | (1u64 << c));
            }
        }
    }
    for bitmap in [0, 1, 15, u64::MAX] {
        assert!(sparse_membership(&expression(bitmap, Expr::Register(Reg(0)), false)).is_none());
    }
    assert!(
        sparse_membership(&expression(
            9,
            Expr::load(Expr::Register(Reg(0)), Width::U8),
            false
        ))
        .is_none()
    );
    let dynamic = Expr::binary(
        B::And,
        Expr::binary(B::Shr, Expr::Register(Reg(0)), Expr::Register(Reg(1))),
        Expr::Const(1),
    );
    assert!(sparse_membership(&dynamic).is_none());
}
#[test]
#[ignore = "requires NIRVANA_Z3; proves sparse membership for arbitrary u64 counts"]
fn sparse_membership_preserves_modulo_counts_and_replays_a_wrong_mask() {
    use crate::verification::verify::{Solver, Verdict};
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap());
    for bitmap in [9, 1 | (1u64 << 63), 1 | (1u64 << 31) | (1u64 << 63)] {
        let original = expression(bitmap, Expr::Register(Reg(0)), false);
        let view = sparse_membership(&original).unwrap();
        let lower = |mask| {
            view.values
                .iter()
                .map(|&value| {
                    Expr::binary(
                        B::Eq,
                        Expr::binary(B::And, view.index.clone(), Expr::Const(mask)),
                        Expr::Const(value),
                    )
                })
                .reduce(|a, z| Expr::binary(B::Or, a, z))
                .unwrap()
        };
        assert_eq!(
            solver.check(&original, &lower(63)),
            Verdict::EquivalentUnderModel
        );
        if bitmap >> 63 != 0 {
            assert!(matches!(
                solver.check(&original, &lower(31)),
                Verdict::Counterexample(_)
            ));
        }
    }
}
