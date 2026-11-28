use super::*;
use nirvana::ir::UnaryOp;

fn clips(value: Expr, width: Width) -> [Expr; 3] {
    [
        Expr::unary(UnaryOp::Extract { start: 0, width }, value.clone()),
        b(BinaryOp::And, value.clone(), c(width.mask())),
        b(BinaryOp::And, c(width.mask()), value),
    ]
}

fn loop_with(assignments: Vec<Assignment>) -> Vec<Node> {
    vec![Node::Loop(vec![
        guard(b(BinaryOp::Ult, r(0), r(2))),
        step(assignments),
        Node::Continue,
    ])]
}

#[test]
fn direct_and_copyback_word_steps_name_counter_lifetimes() {
    for width in [Width::U8, Width::U16, Width::U32, Width::U64] {
        for delta in [1, 3, u64::MAX] {
            for update in clips(b(BinaryOp::Add, r(0), c(delta)), width) {
                for assignments in [
                    vec![set(0, update.clone())],
                    vec![set(3, update.clone()), set(0, r(3))],
                ] {
                    assert_eq!(
                        infer(&loop_with(assignments), slots).get(&0),
                        Some(&ValueRole::Counter),
                        "{width:?}/{delta}/{update:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn zero_residues_mask_holes_and_changed_producers_stay_ambiguous() {
    let updates = [
        b(BinaryOp::And, b(BinaryOp::Add, r(0), c(256)), c(255)),
        b(BinaryOp::And, b(BinaryOp::Add, r(0), c(1)), c(0xf0)),
        Expr::unary(UnaryOp::SignExtend(Width::U8), b(BinaryOp::Add, r(0), c(1))),
        b(BinaryOp::And, b(BinaryOp::Add, r(1), c(1)), c(255)),
    ];
    for update in updates {
        assert_ne!(
            infer(&loop_with(vec![set(0, update)]), slots).get(&0),
            Some(&ValueRole::Counter)
        );
    }
    // A zero step with a projection is a real write, rather than an ignored
    // identity copy which could make a different update look uniformly affine.
    for projection in clips(r(0), Width::U8) {
        assert_ne!(
            infer(
                &loop_with(vec![
                    set(0, projection),
                    set(0, b(BinaryOp::Add, r(0), c(1)))
                ]),
                slots
            )
            .get(&0),
            Some(&ValueRole::Counter)
        );
    }
    let update = b(BinaryOp::And, b(BinaryOp::Add, r(0), c(1)), c(255));
    for mutation in [set(0, r(1)), set(3, r(1))] {
        assert_ne!(
            infer(
                &loop_with(vec![set(3, update.clone()), mutation, set(0, r(3))]),
                slots
            )
            .get(&0),
            Some(&ValueRole::Counter)
        );
    }
}
