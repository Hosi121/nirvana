use super::*;

fn program(value: Expr) -> Program {
    Program::new(
        0,
        2,
        vec![IrInstruction {
            address: 0,
            size: 1,
            assignments: vec![Assignment {
                destination: Reg(1).into(),
                value,
            }],
            control: Control::Return(Expr::Register(Reg(1))),
        }],
    )
    .unwrap()
}

#[test]
fn shift_count_views_preserve_full_state_and_faults_for_high_counts() {
    for op in [B::Shl, B::Shr, B::AShr] {
        let raw = Expr::Register(Reg(0));
        for count in [
            raw.clone(),
            Expr::unary(
                U::Extract {
                    start: 0,
                    width: Width::U8,
                },
                raw.clone(),
            ),
            Expr::unary(U::SignExtend(Width::U8), raw.clone()),
            Expr::binary(B::And, Expr::Const(255), raw.clone()),
            Expr::binary(B::And, raw.clone(), Expr::Const(31)),
            Expr::load(raw.clone(), Width::U8),
            Expr::select(
                raw.clone(),
                Expr::Const(65),
                Expr::load(Expr::Const(999), Width::U64),
            ),
        ] {
            let source = program(Expr::binary(op, Expr::Const(0x876543219abcdef0), count));
            let view = explicit(&source, &mut Work::new()).unwrap();
            for n in (0..=255).chain([4096, 0x8000000000000080, u64::MAX]) {
                for budget in [0, 1, 2] {
                    let memory: Vec<_> = (0..=255).collect();
                    assert_eq!(
                        source
                            .run_with_memory(&[n, 0xabc], 0, &memory, budget)
                            .unwrap(),
                        view.run_with_memory(&[n, 0xabc], 0, &memory, budget)
                            .unwrap(),
                        "{op:?} count={n} budget={budget}"
                    );
                }
            }
        }
    }
}

#[test]
fn count_correspondence_rejects_changed_values_loads_and_effect_order() {
    let r = Expr::Register(Reg(0));
    let source = program(Expr::binary(
        B::Shr,
        Expr::load(r.clone(), Width::U64),
        r.clone(),
    ));
    let view = explicit(&source, &mut Work::new()).unwrap();
    assert!(check(&source, &view, &mut Work::new()).is_some());
    for value in [
        Expr::binary(B::Shr, Expr::load(r.clone(), Width::U32), r.clone()),
        Expr::binary(B::Shr, r.clone(), Expr::load(r.clone(), Width::U64)),
        Expr::binary(
            B::Shr,
            Expr::load(r.clone(), Width::U64),
            Expr::binary(B::And, r.clone(), Expr::Const(31)),
        ),
        Expr::binary(B::Shl, Expr::load(r.clone(), Width::U64), r.clone()),
    ] {
        let changed = program(value);
        assert!(check(&source, &changed, &mut Work::new()).is_none());
    }
    // An ordinary operand is never interchangeable with its low six bits.
    let source = program(r.clone());
    let view = program(Expr::binary(B::And, r, Expr::Const(63)));
    assert!(check(&source, &view, &mut Work::new()).is_none());
}
