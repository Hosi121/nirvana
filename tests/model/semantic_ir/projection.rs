use super::*;
use nirvana::ir::{AccessKind, AccessSize, MemoryCheck};

fn index(value: Expr) -> Expr {
    b(B::And, value, c(63))
}
fn sample(guarded: bool, implicit: bool) -> Program {
    let mut first = vec![];
    if guarded {
        first.push(set(
            10,
            Expr::check_memory(
                r(x86::RDI),
                MemoryCheck::new(AccessSize::new(16).unwrap(), 16, AccessKind::Read).unwrap(),
            ),
        ));
    }
    first.push(set(0, Expr::load(r(x86::RDI), Width::U64)));
    Program::new(
        0,
        32,
        vec![
            IrInstruction {
                address: 0,
                size: 1,
                assignments: first,
                control: Control::Next,
            },
            IrInstruction {
                address: 1,
                size: 1,
                assignments: vec![
                    set(
                        1,
                        b(B::Shl, c(1), if implicit { r(0) } else { index(r(0)) }),
                    ),
                    store(0, c(99)),
                    set(
                        2,
                        b(
                            B::Shr,
                            r(0),
                            if implicit {
                                Expr::unary(
                                    nirvana::ir::UnaryOp::Extract {
                                        start: 0,
                                        width: Width::U8,
                                    },
                                    r(0),
                                )
                            } else {
                                index(r(0))
                            },
                        ),
                    ),
                ],
                control: Control::Return(b(B::Xor, r(1), r(2))),
            },
        ],
    )
    .unwrap()
}

#[test]
fn shared_masks_capture_after_the_original_read_and_preserve_every_prefix() {
    for (guarded, implicit) in [(false, false), (true, false), (false, true), (true, true)] {
        let source = sample(guarded, implicit);
        let plan = SemanticPlan::analyze(&source).unwrap();
        assert_eq!(plan.evidence().projections, 1);
        assert_eq!(plan.evidence().inputs, 0);
        assert_eq!(plan.evidence().divisions, 0);
        assert!(plan.evidence().replaced_subtrees >= 2);
        let lowering = plan.lowering(&source).unwrap();
        assert!(lowering.validate());
        // The capture follows the actual Load inside that same machine step.
        let first = &lowering.program().instructions()[0];
        assert_eq!(
            first.assignments.len(),
            source.instructions()[0].assignments.len() + 1
        );
        assert_eq!(
            first.assignments.last().unwrap().destination,
            Reg(32).into()
        );
        for size in [0, 1, 7, 8, 15, 16, 32] {
            let memory: Vec<_> = (0..size).map(|i| (i * 29 + 7) as u8).collect();
            for address in [0, 4095, 4096, 4097, 4104, 4112, u64::MAX] {
                let mut input: Vec<_> = (0..32)
                    .map(|r| 0xfedcba9876543210u64.wrapping_add(r))
                    .collect();
                input[x86::RDI] = address;
                for initial in [0, u64::MAX] {
                    let mut extended = input.clone();
                    extended.resize(lowering.program().register_count(), initial);
                    for budget in 0..=3 {
                        let expected = source
                            .run_with_memory(&input, 4096, &memory, budget)
                            .unwrap();
                        let actual = lowering
                            .program()
                            .run_with_memory(&extended, 4096, &memory, budget)
                            .unwrap();
                        assert_eq!(
                            lowering.project_report(actual),
                            Some(expected),
                            "guard={guarded} size={size} address={address} budget={budget}"
                        );
                    }
                }
            }
        }
        let mut changed = lowering.program().instructions().to_vec();
        changed[0].assignments.last_mut().unwrap().value = c(0);
        let changed = Program::new(0, lowering.program().register_count(), changed).unwrap();
        assert!(!validate(&source, &plan, &changed));
        if guarded {
            let mut changed = lowering.program().instructions().to_vec();
            changed[0].assignments[0].value = Expr::check_memory(
                r(x86::RDI),
                MemoryCheck::new(AccessSize::new(16).unwrap(), 1, AccessKind::Write).unwrap(),
            );
            let changed = Program::new(0, lowering.program().register_count(), changed).unwrap();
            assert!(!validate(&source, &plan, &changed));
        }
    }
}

#[test]
fn raw_reloads_register_overwrites_and_mask_holes_do_not_share_values() {
    for reload in [false, true] {
        let source = make(
            vec![
                set(0, Expr::load(r(x86::RDI), Width::U64)),
                set(1, index(r(0))),
                set(
                    0,
                    if reload {
                        Expr::load(r(x86::RDI), Width::U64)
                    } else {
                        r(3)
                    },
                ),
                set(2, index(r(0))),
            ],
            Control::Return(b(B::Xor, r(1), r(2))),
        );
        assert!(SemanticPlan::analyze(&source).is_none());
    }
    for mask in [0, 1, 0xf0, u64::MAX] {
        let expression = b(B::And, r(0), c(mask));
        let source = make(
            vec![set(1, expression.clone()), set(2, expression)],
            Control::Return(b(B::Xor, r(1), r(2))),
        );
        assert!(SemanticPlan::analyze(&source).is_none());
    }
}

#[test]
fn shared_count_captures_keep_an_existing_rotate_kernel_intact() {
    let rotate = b(
        B::Or,
        b(B::Shl, r(0), r(1)),
        b(B::Shr, r(0), b(B::Sub, c(0), r(1))),
    );
    let source = make(
        vec![
            set(2, rotate.clone()),
            set(3, b(B::Shl, c(1), r(1))),
            set(4, b(B::Shr, r(5), r(1))),
        ],
        Control::Return(b(B::Xor, r(2), b(B::Xor, r(3), r(4)))),
    );
    let plan = SemanticPlan::analyze(&source).unwrap();
    assert_eq!(plan.evidence().projections, 1);
    let lowering = plan.lowering(&source).unwrap();
    let assignment = lowering.program().instructions()[0]
        .assignments
        .iter()
        .find(|a| a.destination == Reg(2).into())
        .unwrap();
    assert_eq!(assignment.value, rotate);
    for n in [0, 1, 31, 63, 64, 65, 255, 256, u64::MAX] {
        let mut input = [0; 32];
        input[0] = 0x8765432101234567;
        input[1] = n;
        input[5] = 0xfedcba9876543210;
        compare(&source, lowering.program(), &input, &[], true);
    }
}

#[test]
fn compiler_bit_positions_are_shared_before_readable_allocation() {
    let scratch = native::Scratch::new();
    let object = scratch.0.join("set.o");
    native::object(
        &native::fixture_root().join("bitsets/set.c"),
        &object,
        "-O2",
        "fixture",
    );
    let source = nirvana::frontend::lift_elf(&std::fs::read(object).unwrap(), "fixture")
        .unwrap()
        .program;
    let output = nirvana::readable::emit_readable_c_with_storage_provenance(
        &source,
        nirvana::readable::ReadableOptions {
            stack_register: Some(Reg(x86::RSP)),
            recover_objects: true,
            coalesce_locals: true,
            compact_memory: true,
        },
    )
    .unwrap();
    let nirvana::readable::StorageProvenance::Captured(snapshot) = &output.storage_provenance
    else {
        panic!()
    };
    assert!(
        output.semantic_evidence.is_some_and(|e| e.projections > 0),
        "prepared source: {:#?}",
        snapshot.source.instructions()
    );
    let body = output
        .code
        .split("uint64_t nirvana_readable(")
        .nth(1)
        .unwrap();
    assert_eq!(body.matches(" & 63").count(), 1, "{body}");
    assert!(body.contains("uint8_t"), "{body}");
}
