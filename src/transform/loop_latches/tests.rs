use super::*;
use crate::ir::{Assignment, IrInstruction, Width};

fn r(n: usize) -> Expr {
    Expr::Register(Reg(n))
}
fn b(op: B, a: Expr, z: Expr) -> Expr {
    Expr::binary(op, a, z)
}
fn set(n: usize, value: Expr) -> Assignment {
    Assignment {
        destination: Reg(n).into(),
        value,
    }
}
fn ins(address: u64, assignments: Vec<Assignment>, control: Control) -> IrInstruction {
    IrInstruction {
        address,
        size: 1,
        assignments,
        control,
    }
}
fn fixture() -> Program {
    Program::new(
        0,
        6,
        vec![
            ins(
                0,
                vec![
                    set(0, Expr::Const(0)),
                    set(1, Expr::Const(0)),
                    set(
                        2,
                        b(
                            B::Add,
                            b(B::And, b(B::Shr, r(5), Expr::Const(1)), Expr::Const(3)),
                            Expr::Const(1),
                        ),
                    ),
                ],
                Control::Jump(6),
            ),
            ins(
                1,
                vec![
                    Assignment {
                        destination: Place::Memory {
                            address: b(B::Add, r(4), r(0)),
                            width: Width::U8,
                        },
                        value: r(1),
                    },
                    set(1, b(B::Add, r(1), Expr::Const(3))),
                ],
                Control::Jump(4),
            ),
            ins(
                4,
                vec![set(0, b(B::Add, r(0), Expr::Const(1)))],
                Control::Branch {
                    condition: b(B::Eq, r(2), r(0)),
                    target: 9,
                },
            ),
            ins(5, vec![], Control::Jump(6)),
            ins(
                6,
                vec![],
                Control::Branch {
                    condition: b(B::And, r(5), Expr::Const(1)),
                    target: 1,
                },
            ),
            ins(
                7,
                vec![
                    set(0, b(B::Add, r(0), Expr::Const(1))),
                    set(1, b(B::Add, r(1), Expr::Const(7))),
                ],
                Control::Branch {
                    condition: b(B::Ne, r(0), r(2)),
                    target: 6,
                },
            ),
            ins(8, vec![], Control::Jump(9)),
            ins(
                9,
                vec![Assignment {
                    destination: Place::Memory {
                        address: r(4),
                        width: Width::U8,
                    },
                    value: r(1),
                }],
                Control::Return(b(B::Xor, r(0), r(1))),
            ),
        ],
    )
    .unwrap()
}

#[test]
fn source_matching_and_frames_bind_the_original_outside_and_guard_operands() {
    let source = fixture();
    let original = source.instructions().to_vec();
    let found = matches(&source).unwrap();
    assert!(!found.is_empty());
    let (proposal, cuts) = propose(&source, &found[0]).unwrap();
    assert!(proposal.frame().outside_instructions > 0);
    assert!(!cuts.is_empty());
    assert!(proposal.problem(&cuts).is_ok());
    assert_eq!(source.instructions(), original);
    let mut foreign = found[0].clone();
    foreign.counter = Reg(3);
    assert!(matches!(propose(&source, &foreign), Err(Error::Source)));
    let mut changed = proposal.program().instructions().to_vec();
    changed[0].assignments[0].value = Expr::Const(1);
    let changed = Program::new(0, 6, changed).unwrap();
    assert!(region_rewrite::Proposal::new(&source, &changed, 6, &[6, 9]).is_err());
}

#[test]
fn dependent_or_faulting_updates_and_different_increments_do_not_move() {
    let source = fixture();
    for value in [b(B::Add, r(1), r(0)), Expr::load(r(4), Width::U8)] {
        let mut rows = source.instructions().to_vec();
        rows.iter_mut()
            .find(|i| i.address == 7)
            .unwrap()
            .assignments[1]
            .value = value;
        let changed = Program::new(0, 6, rows).unwrap();
        assert!(matches(&changed).unwrap().is_empty());
    }
    let mut rows = source.instructions().to_vec();
    rows.iter_mut()
        .find(|i| i.address == 7)
        .unwrap()
        .assignments[0]
        .value = b(B::Add, r(0), Expr::Const(2));
    assert!(
        matches(&Program::new(0, 6, rows).unwrap())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn repeated_counter_writes_are_rejected_without_revisiting_each_occurrence() {
    let source = fixture();
    let mut rows = source.instructions().to_vec();
    rows.iter_mut()
        .find(|i| i.address == 4)
        .unwrap()
        .assignments = vec![set(0, b(B::Add, r(0), Expr::Const(1))); 2000];
    assert!(
        matches(&Program::new(0, 6, rows).unwrap())
            .unwrap()
            .is_empty()
    );
}

#[test]
#[ignore = "requires NIRVANA_Z3; proves checked latch movement and replays a wrong update"]
fn proved_latches_keep_complete_ram_first_faults_and_both_private_initializers() {
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap());
    let source = fixture();
    let recovered = recover(&source, &[Reg(4), Reg(5)], &solver)
        .unwrap()
        .unwrap();
    recovered.validate().unwrap();
    for address in [0x1000, 0x100f, 0x1010, u64::MAX] {
        for choice in [0, 1, 2, 7, u64::MAX] {
            for fresh in [0, u64::MAX] {
                let mut input = vec![fresh; 6];
                input[4] = address;
                input[5] = choice;
                let mapped = recovered.extend_input(&input, fresh).unwrap();
                let memory: Vec<_> = (1..=16).collect();
                let a = source
                    .run_with_memory(&input, 0x1000, &memory, 1000)
                    .unwrap();
                let z = recovered
                    .program()
                    .run_with_memory(&mapped, 0x1000, &memory, 1000)
                    .unwrap();
                assert_eq!(a.status, z.status);
                assert_eq!(a.state.memory, z.state.memory);
            }
        }
    }
    let found = matches(&source).unwrap().remove(0);
    let (proposal, _) = propose(&source, &found).unwrap();
    let mut rows = proposal.program().instructions().to_vec();
    rows.iter_mut()
        .find(|i| i.address == 7)
        .unwrap()
        .assignments[0]
        .value = b(B::Add, r(1), Expr::Const(8));
    let wrong = Program::new(0, 6, rows).unwrap();
    let wrong = region_rewrite::Proposal::new(&source, &wrong, 6, &[6, 9]).unwrap();
    assert!(matches!(
        wrong.query().check(&solver),
        region::Verdict::Counterexample(_)
    ));
}
