use super::*;

fn load(reg: usize) -> Expr {
    Expr::load(r(reg), Width::U64)
}
fn bounded(condition: Expr, taken: Expr, not_taken: Expr) -> Program {
    program(vec![ins(
        0,
        vec![set(1, b(B::And, r(0), c(63)))],
        Control::Return(Expr::select(condition, taken, not_taken)),
    )])
}
fn with_return(source: &Program, value: Expr) -> Program {
    let mut instructions = source.instructions().to_vec();
    instructions.last_mut().unwrap().control = Control::Return(value);
    Program::new(0, 8, instructions).unwrap()
}
fn reject(source: &Program, candidate: &Program) {
    let plan = BitPlan::analyze(source).unwrap();
    assert!(known_bits::validate(source, plan.graph(), plan.values(), candidate).is_err());
}

#[test]
fn original_pure_predicate_facts_choose_each_lazy_arm_and_keep_its_reads() {
    for truth in [false, true] {
        let condition = if truth {
            b(B::Ult, r(1), c(64))
        } else {
            b(B::Ule, c(64), r(1))
        };
        let source = bounded(condition, load(7), load(6));
        let candidate = checked(&source);
        assert_eq!(
            candidate.instructions()[0].control,
            Control::Return(load(if truth { 7 } else { 6 }))
        );
        reject(
            &source,
            &with_return(&source, load(if truth { 6 } else { 7 })),
        );
        reject(&source, &with_return(&source, Expr::load(r(7), Width::U8)));
        let mut unknown = source.instructions().to_vec();
        unknown[0].assignments[0].value = r(0);
        let unknown = Program::new(0, 8, unknown).unwrap();
        reject(&unknown, &candidate);
    }
}

#[test]
fn a_selected_constant_can_discard_an_unevaluated_faulting_load() {
    for truth in [false, true] {
        let condition = if truth {
            b(B::Ult, r(1), c(64))
        } else {
            b(B::Ule, c(64), r(1))
        };
        let (taken, not_taken) = if truth {
            (c(37), load(6))
        } else {
            (load(6), c(37))
        };
        let source = bounded(condition, taken, not_taken);
        let candidate = checked(&source);
        assert_eq!(candidate.instructions()[0].control, Control::Return(c(37)));
        reject(&source, &with_return(&source, c(38)));
    }
}

#[test]
fn effectful_true_predicates_and_unknown_predicates_keep_their_evaluation() {
    for condition in [
        r(0),
        b(B::Ne, b(B::Or, Expr::load(r(7), Width::U8), c(1)), c(0)),
        b(B::Eq, b(B::And, Expr::load(r(7), Width::U8), c(0)), c(0)),
    ] {
        let source = program(vec![ins(
            0,
            vec![],
            Control::Return(Expr::select(condition, c(37), c(38))),
        )]);
        reject(&source, &with_return(&source, c(37)));
        reject(&source, &with_return(&source, c(38)));
        let plan = BitPlan::analyze(&source).unwrap();
        if let Some((candidate, _)) = plan.propose(&source) {
            assert!(matches!(
                candidate.instructions()[0].control,
                Control::Return(Expr::Select { .. })
            ));
            compare(&source, &candidate);
        }
    }
}

#[test]
fn nested_choices_preserve_original_read_cursors_and_following_fault_order() {
    let choice = Expr::select(
        b(B::Ult, r(1), c(64)),
        Expr::select(b(B::Ule, c(64), r(1)), load(6), load(7)),
        load(0),
    );
    let tail = Expr::load(b(B::Add, r(7), c(8)), Width::U64);
    let source = program(vec![ins(
        0,
        vec![set(1, b(B::And, r(0), c(63)))],
        Control::Return(b(B::Add, choice, tail.clone())),
    )]);
    let candidate = checked(&source);
    assert_eq!(
        candidate.instructions()[0].control,
        Control::Return(b(B::Add, load(7), tail.clone()))
    );
    reject(&source, &with_return(&source, b(B::Add, tail, load(7))));
    reject(&source, &with_return(&source, load(7)));
}

#[test]
fn all_phi_predecessors_must_support_the_predicate_before_selecting_an_arm() {
    let source = program(vec![
        ins(
            0,
            vec![],
            Control::Branch {
                condition: r(0),
                target: 2,
            },
        ),
        ins(1, vec![set(1, b(B::And, r(0), c(31)))], Control::Jump(3)),
        ins(2, vec![set(1, b(B::And, r(0), c(63)))], Control::Next),
        ins(
            3,
            vec![],
            Control::Return(Expr::select(b(B::Ult, r(1), c(64)), load(7), load(6))),
        ),
    ]);
    let candidate = checked(&source);
    assert_eq!(
        candidate.instructions()[3].control,
        Control::Return(load(7))
    );
    let mut unknown = source.instructions().to_vec();
    unknown[2].assignments[0].value = r(6);
    let unknown = Program::new(0, 8, unknown).unwrap();
    reject(&unknown, &candidate);
}

#[test]
fn lazy_purity_composes_through_predicates_and_discarded_pure_operands() {
    let predicate = Expr::select(c(0), load(6), c(1));
    let source = program(vec![ins(
        0,
        vec![],
        Control::Return(Expr::select(predicate, load(7), load(6))),
    )]);
    let candidate = checked(&source);
    assert_eq!(
        candidate.instructions()[0].control,
        Control::Return(load(7))
    );

    let never_loaded = Expr::select(c(0), load(6), c(5));
    let source = program(vec![ins(
        0,
        vec![],
        Control::Return(b(B::Mul, never_loaded, c(0))),
    )]);
    let candidate = checked(&source);
    assert_eq!(candidate.instructions()[0].control, Control::Return(c(0)));

    let condition = b(B::Eq, b(B::And, load(7), c(0)), c(0));
    let effectful = Expr::select(condition, c(5), c(6));
    let source = program(vec![ins(
        0,
        vec![],
        Control::Return(b(B::Mul, effectful, c(0))),
    )]);
    reject(&source, &with_return(&source, c(0)));
}
