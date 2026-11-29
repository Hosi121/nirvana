use super::*;
use crate::model::ir::{
    Assignment, BinaryOp as B, Control, Expr as E, IrInstruction, Place, RunStatus, Width,
};
use crate::verification::verify::Solver;

fn r(n: usize) -> E {
    E::Register(Reg(n))
}
fn bin(op: B, a: E, b: E) -> E {
    E::binary(op, a, b)
}
fn fixture(exit: u64) -> Program {
    let mut code = vec![
        IrInstruction {
            address: 0,
            size: 1,
            assignments: vec![],
            control: Control::Jump(10),
        },
        IrInstruction {
            address: exit,
            size: 1,
            assignments: vec![],
            control: Control::Return(bin(B::Xor, r(1), r(3))),
        },
    ];
    for lane in 0..5u64 {
        let pc = 10 + lane * 10;
        let k = lane + 2;
        let next = if lane == 4 { exit } else { pc + 10 };
        code.push(IrInstruction {
            address: pc,
            size: 1,
            assignments: vec![],
            control: Control::Branch {
                condition: bin(B::Eq, r(0), E::Const(k)),
                target: exit,
            },
        });
        code.push(IrInstruction {
            address: pc + 1,
            size: 1,
            assignments: vec![],
            control: Control::Branch {
                condition: bin(B::And, r(1), E::Const(1 << k)),
                target: next,
            },
        });
        let address = bin(B::Add, r(2), bin(B::Mul, r(3), E::Const(8)));
        code.push(IrInstruction {
            address: pc + 2,
            size: 1,
            assignments: vec![
                Assignment {
                    destination: Place::Memory {
                        address: address.clone(),
                        width: Width::U32,
                    },
                    value: E::Const(k),
                },
                Assignment {
                    destination: Place::Memory {
                        address: bin(B::Add, address, E::Const(4)),
                        width: Width::U32,
                    },
                    value: r(4),
                },
                Assignment {
                    destination: Reg(3).into(),
                    value: bin(B::Add, r(3), E::Const(1)),
                },
                Assignment {
                    destination: Reg(1).into(),
                    value: bin(B::Or, r(1), E::Const(1 << k)),
                },
            ],
            control: Control::Jump(next),
        });
    }
    Program::new(0, 5, code).unwrap()
}
fn solver() -> Solver {
    Solver::new(std::env::var_os("NIRVANA_Z3").unwrap())
        .with_timeout(std::time::Duration::from_secs(15))
}
fn same_endpoints(source: &Program, candidate: &Program) {
    for limit in [0, 1, 2, 3, 4, 5, 6, 7, u64::MAX] {
        for visited in [0, 4, 20, 0xff, u64::MAX] {
            for tail in [0, 1, u64::MAX] {
                for pointer in [99, 100, 101, 107, 108, u64::MAX] {
                    for size in [0, 7, 16, 48] {
                        let input = [limit, visited, pointer, tail, 0x1234_5678_9abc_def0];
                        let ram: Vec<_> = (0..size).map(|n| (n * 29 + 7) as u8).collect();
                        let expected = source.run_with_memory(&input, 100, &ram, 500).unwrap();
                        for poison in [0, u64::MAX] {
                            let mut extended = input.to_vec();
                            extended.resize(candidate.register_count(), poison);
                            let actual = candidate
                                .run_with_memory(&extended, 100, &ram, 500)
                                .unwrap();
                            assert!(!matches!(actual.status, RunStatus::Suspended));
                            assert_eq!(actual.status, expected.status);
                            assert_eq!(actual.state.memory, expected.state.memory);
                        }
                    }
                }
            }
        }
    }
}
#[test]
fn proposals_preserve_memory_first_faults_and_original_source_in_both_exit_orders() {
    for exit in [5, 100] {
        let source = fixture(exit);
        let original = source.instructions().to_vec();
        let p = propose(&source).unwrap().unwrap();
        assert_eq!(p.source().instructions(), original);
        assert_eq!(source.instructions(), original);
        assert_eq!(p.offsets(), [2, 3, 4, 5, 6]);
        assert_eq!(p.rounds(), 6);
        same_endpoints(&source, p.program());
        let problem = p.verification_problem().unwrap();
        assert_eq!(problem.composition().cuts().len(), 6);
        for cut in &problem.composition().cuts()[1..] {
            assert!(cut.shared.contains(&p.source_region().return_register()));
        }
    }
}
#[test]
fn frames_reject_external_entries_changed_outside_effects_and_future_private_reads() {
    let mut code = fixture(100).instructions().to_vec();
    code[0].control = Control::Branch {
        condition: r(4),
        target: 30,
    };
    code.push(IrInstruction {
        address: 1,
        size: 1,
        assignments: vec![],
        control: Control::Jump(10),
    });
    let source = Program::new(0, 5, code).unwrap();
    let p = propose(&source).unwrap().unwrap();
    let outputs = extraction::live_out::derive(&p.before).unwrap();
    assert_eq!(
        super::super::region_frame::validate(&p.padded, &p.program, &p.before, &outputs),
        Err(FrameError::Entry)
    );
    let p = propose(&fixture(100)).unwrap().unwrap();
    let outputs = extraction::live_out::derive(&p.before).unwrap();
    for new_return in [bin(B::Add, r(1), E::Const(2)), E::Register(p.counter)] {
        let mut code = p.program.instructions().to_vec();
        code.iter_mut().find(|i| i.address == 100).unwrap().control = Control::Return(new_return);
        let changed = Program::new(0, p.program.register_count(), code).unwrap();
        assert!(
            super::super::region_frame::validate(&p.padded, &changed, &p.before, &outputs).is_err()
        );
    }
}
#[test]
fn limits_nonuniform_shapes_foreign_sources_and_missing_solver_keep_candidates_unsealed() {
    let constant = Program::new(
        0,
        1,
        vec![IrInstruction {
            address: 0,
            size: 1,
            assignments: vec![],
            control: Control::Return(E::Const(0)),
        }],
    )
    .unwrap();
    assert!(propose(&constant).unwrap().is_none());
    let source = fixture(100);
    let mut p = propose(&source).unwrap().unwrap();
    assert!(
        p.verify(&Solver::new("/missing/guarded-region-solver"))
            .is_err()
    );
    p.padded = constant;
    assert!(matches!(p.verification_problem(), Err(Error::Source)));
    let mut code = source.instructions().to_vec();
    code.iter_mut()
        .find(|i| i.address == 22)
        .unwrap()
        .assignments[0]
        .value = E::load(r(4), Width::U8);
    assert!(
        propose(&Program::new(0, 5, code).unwrap())
            .unwrap()
            .is_none()
    );
}
#[test]
#[ignore = "requires NIRVANA_Z3; proves both exit layouts and rejects altered stores/completion"]
fn source_bound_guarded_regions_have_real_proofs_and_replayed_negative_controls() {
    let solver = solver();
    for exit in [5, 100] {
        let p = propose(&fixture(exit)).unwrap().unwrap();
        let v = p.verify(&solver).unwrap();
        v.validate().unwrap();
        assert_eq!(v.proof().checked(), 12);
        assert_eq!(v.frame().outside_instructions, 2);
    }
    let p = propose(&fixture(100)).unwrap().unwrap();
    let mut bad = p.clone();
    let mut code = bad.program.instructions().to_vec();
    let store = code
        .iter_mut()
        .filter(|i| i.address >= bad.feedback)
        .flat_map(|i| i.assignments.iter_mut())
        .find(|a| matches!(a.destination, Place::Memory { .. }))
        .unwrap();
    store.value = bin(B::Add, store.value.clone(), E::Const(1));
    bad.program = Program::new(0, bad.program.register_count(), code).unwrap();
    match bad.verify(&solver) {
        Err(Error::Unproved(f)) => assert!(matches!(f.verdict, region::Verdict::Counterexample(_))),
        e => panic!("changed store must have a replayed local counterexample: {e:?}"),
    }
    let mut bad = p;
    let mut code = bad.program.instructions().to_vec();
    let increment = code
        .iter_mut()
        .filter(|i| i.address >= bad.feedback)
        .flat_map(|i| i.assignments.iter_mut())
        .find(|a| {
            a.destination == Place::Register(bad.counter)
                && matches!(a.value, E::Binary(B::Add, _, _))
        })
        .unwrap();
    increment.value = E::Register(bad.counter);
    bad.program = Program::new(0, bad.program.register_count(), code).unwrap();
    assert!(matches!(bad.verify(&solver), Err(Error::Incomplete(_))));
}

#[test]
#[ignore = "requires NIRVANA_Z3; checks sparse ABI restoration and fresh initializers"]
fn mapped_guarded_recovery_keeps_original_input_ids_and_private_storage_independence() {
    use crate::model::ir::renaming::{self, Unmapped};
    let mapping: std::collections::BTreeMap<_, _> = [73, 402, 3, 11, 701]
        .into_iter()
        .enumerate()
        .map(|(n, id)| (n, Reg(id)))
        .collect();
    let source = renaming::relabel(&fixture(100), 740, &mapping, Unmapped::Reject).unwrap();
    let parameters: Vec<_> = (0..5).map(|n| mapping[&n]).collect();
    let recovered = recover(&source, &parameters, &solver()).unwrap().unwrap();
    recovered.validate().unwrap();
    assert_eq!(recovered.parameters(), parameters);
    assert!(recovered.extend_input(&[], 0).is_err());
    assert_eq!(recovered.source().instructions(), source.instructions());
    for bound in [0, 2, 3, 6, 7, u64::MAX] {
        for visited in [0, 4, 0xff] {
            for pointer in [99, 100, 101, 139, u64::MAX] {
                let mut input = vec![0x5a5a_0123_4567_89ab; 740];
                for (n, value) in [bound, visited, pointer, 0, 0xaabb_ccdd]
                    .into_iter()
                    .enumerate()
                {
                    input[mapping[&n].0] = value;
                }
                let ram = vec![37; 48];
                let expected = source.run_with_memory(&input, 100, &ram, 500).unwrap();
                for poison in [0, u64::MAX] {
                    let extended = recovered.extend_input(&input, poison).unwrap();
                    let actual = recovered
                        .program()
                        .run_with_memory(&extended, 100, &ram, 500)
                        .unwrap();
                    assert_eq!(actual.status, expected.status);
                    assert_eq!(actual.state.memory, expected.state.memory);
                }
            }
        }
    }
}
