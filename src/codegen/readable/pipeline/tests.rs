use super::*;
use crate::dataflow::value_width;
use std::sync::Arc;

fn source() -> Program {
    Program::new(
        0,
        8,
        vec![crate::ir::IrInstruction {
            address: 0,
            size: 1,
            assignments: vec![
                Assignment {
                    destination: Reg(0).into(),
                    value: Expr::load(Expr::Register(Reg(7)), Width::U8),
                },
                Assignment {
                    destination: Reg(1).into(),
                    value: Expr::binary(BinaryOp::Add, Expr::Register(Reg(0)), Expr::Const(1)),
                },
                Assignment {
                    destination: Place::Memory {
                        address: Expr::binary(
                            BinaryOp::Add,
                            Expr::Register(Reg(7)),
                            Expr::Const(1),
                        ),
                        width: Width::U8,
                    },
                    value: Expr::Register(Reg(1)),
                },
            ],
            control: Control::Return(Expr::binary(
                BinaryOp::Xor,
                Expr::Register(Reg(0)),
                Expr::Register(Reg(1)),
            )),
        }],
    )
    .unwrap()
}

#[test]
fn final_declaration_placement_preserves_ranking_and_prepared_storage() {
    use crate::ir::IrInstruction;
    let source = Program::new(
        0,
        4,
        vec![
            IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![],
                control: Control::Branch {
                    condition: Expr::Register(Reg(0)),
                    target: 2,
                },
            },
            IrInstruction {
                address: 1,
                size: 1,
                assignments: vec![Assignment {
                    destination: Place::Memory {
                        address: Expr::Register(Reg(1)),
                        width: Width::U8,
                    },
                    value: Expr::Const(3),
                }],
                control: Control::Jump(3),
            },
            IrInstruction {
                address: 2,
                size: 1,
                assignments: vec![Assignment {
                    destination: Place::Memory {
                        address: Expr::Register(Reg(1)),
                        width: Width::U8,
                    },
                    value: Expr::Const(5),
                }],
                control: Control::Next,
            },
            IrInstruction {
                address: 3,
                size: 1,
                assignments: vec![
                    Assignment {
                        destination: Reg(2).into(),
                        value: Expr::load(Expr::Register(Reg(1)), Width::U8),
                    },
                    Assignment {
                        destination: Reg(3).into(),
                        value: Expr::load(
                            Expr::binary(BinaryOp::Add, Expr::Register(Reg(1)), Expr::Const(8)),
                            Width::U8,
                        ),
                    },
                ],
                control: Control::Return(Expr::binary(
                    BinaryOp::Add,
                    Expr::Register(Reg(2)),
                    Expr::Register(Reg(3)),
                )),
            },
        ],
    )
    .unwrap();
    let raw = emit_readable(
        &source,
        EmissionContext::with_storage_provenance(ReadableOptions {
            stack_register: None,
            ..ReadableOptions::default()
        }),
    )
    .unwrap();
    let before_cost = render_cost(&raw);
    let presented = finish(raw.clone());
    assert_ne!(presented.code, raw.code);
    assert_eq!(render_cost(&presented), before_cost);
    assert_eq!(presented.locals, raw.locals);
    assert_eq!(presented.parameters, raw.parameters);
    assert_eq!(finish(presented.clone()).code, presented.code);
    match (&raw.storage_provenance, &presented.storage_provenance) {
        (StorageProvenance::Captured(a), StorageProvenance::Captured(b)) => {
            assert!(Arc::ptr_eq(a, b))
        }
        _ => panic!("both renders retain the identical prepared storage snapshot"),
    }
}

#[test]
fn stored_purpose_names_preserve_candidate_cost_storage_and_wide_reload_types() {
    let source = Program::new(
        0,
        8,
        vec![crate::ir::IrInstruction {
            address: 0,
            size: 1,
            assignments: vec![
                Assignment {
                    destination: Reg(1).into(),
                    value: Expr::unary(crate::ir::UnaryOp::PopulationCount, Expr::Register(Reg(0))),
                },
                Assignment {
                    destination: Place::Memory {
                        address: Expr::Register(Reg(7)),
                        width: Width::U64,
                    },
                    value: Expr::Register(Reg(1)),
                },
                Assignment {
                    destination: Reg(3).into(),
                    value: Expr::load(Expr::Register(Reg(7)), Width::U64),
                },
                Assignment {
                    destination: Place::Memory {
                        address: Expr::Register(Reg(6)),
                        width: Width::U64,
                    },
                    value: Expr::Register(Reg(3)),
                },
                Assignment {
                    destination: Reg(4).into(),
                    value: Expr::load(
                        Expr::binary(BinaryOp::Add, Expr::Register(Reg(6)), Expr::Const(8)),
                        Width::U64,
                    ),
                },
                Assignment {
                    destination: Reg(1).into(),
                    value: Expr::load(Expr::Register(Reg(7)), Width::U64),
                },
                Assignment {
                    destination: Place::Memory {
                        address: Expr::binary(
                            BinaryOp::Add,
                            Expr::Register(Reg(6)),
                            Expr::Const(8),
                        ),
                        width: Width::U64,
                    },
                    value: Expr::binary(
                        BinaryOp::Add,
                        Expr::Register(Reg(1)),
                        Expr::Register(Reg(4)),
                    ),
                },
                Assignment {
                    destination: Reg(1).into(),
                    value: Expr::load(Expr::Register(Reg(7)), Width::U64),
                },
            ],
            control: Control::Return(Expr::Register(Reg(1))),
        }],
    )
    .unwrap();
    let options = ReadableOptions {
        stack_register: Some(Reg(7)),
        recover_objects: true,
        coalesce_locals: true,
        compact_memory: true,
    };
    let raw = emit_readable(&source, EmissionContext::with_storage_provenance(options)).unwrap();
    let before_cost = render_cost(&raw);
    let before_storage: Vec<_> = raw
        .locals
        .iter()
        .map(|l| (&l.registers, l.width, l.signed_width, l.address_width))
        .collect();
    let named = super::super::late_names::finish(raw.clone());
    assert!(
        raw.code != named.code,
        "stored-result name should be visible on the retained wide reload"
    );
    assert_eq!(render_cost(&named), before_cost);
    let after_storage: Vec<_> = named
        .locals
        .iter()
        .map(|l| (&l.registers, l.width, l.signed_width, l.address_width))
        .collect();
    assert_eq!(before_storage, after_storage);
    assert!(
        named
            .locals
            .iter()
            .any(|l| l.role == Some(crate::value_role::ValueRole::BitCount)
                && l.width == Width::U64
                && l.name.starts_with("bit_count"))
    );
    assert_eq!(
        super::super::late_names::finish(named.clone()).code,
        named.code
    );
}

#[test]
fn capture_budget_omission_preserves_normal_render_and_candidate_choice() {
    let source = source();
    let options = ReadableOptions {
        coalesce_locals: true,
        compact_memory: true,
        ..ReadableOptions::default()
    };
    let ordinary = emit_readable_c_with_options(&source, options).unwrap();
    let observed = emit_readable(
        &source,
        EmissionContext {
            view: View::Ordinary,
            initial: None,
            options,
            capture: CapturePolicy::On(StorageCaptureLimits {
                retained_bytes: 0,
                ..STORAGE_CAPTURE_LIMITS
            }),
        },
    )
    .unwrap();
    assert_eq!(ordinary.code, observed.code);
    assert_eq!(ordinary.locals, observed.locals);
    assert_eq!(ordinary.memory_value_rounds, observed.memory_value_rounds);
    assert!(matches!(
        observed.storage_provenance,
        StorageProvenance::Unavailable("storage capture retained-byte limit")
    ));
    assert!(matches!(
        observed.signed_storage_provenance,
        SignedStorageProvenance::Unavailable("storage capture retained-byte limit")
    ));
}

#[test]
fn fallback_render_retains_its_actual_prepared_storage_snapshot() {
    let source = source();
    let reduced = reduce(&source).unwrap();
    let prepared = prepare::prepare_original(
        reduced.program(),
        reduced.parameters(),
        WebRecovery::RenderingFallback(ReadableError::LoopLabelsUnavailable),
        prepare::MemoryRecovery::Disabled,
        CapturePolicy::On(STORAGE_CAPTURE_LIMITS),
    )
    .unwrap();
    let StorageProvenance::Captured(selected) = &prepared.storage_provenance else {
        panic!("bounded fallback must retain its own source");
    };
    let selected = Arc::clone(selected);
    let final_display = Arc::clone(&prepared.program);
    let output = emit_prepared_c(
        &reduced,
        EmissionContext::with_storage_provenance(ReadableOptions::default()),
        prepared,
    )
    .unwrap();
    assert!(matches!(
        output.web_recovery,
        WebRecovery::RenderingFallback(_)
    ));
    let StorageProvenance::Captured(actual) = &output.storage_provenance else {
        panic!("selected fallback snapshot was lost");
    };
    assert!(Arc::ptr_eq(&selected, actual));
    let SignedStorageProvenance::Captured(signed) = &output.signed_storage_provenance else {
        panic!("selected signed fallback snapshot was lost");
    };
    assert!(Arc::ptr_eq(&signed.source, &final_display));
    crate::dataflow::signed_width::validate(&signed.source, &signed.widths).unwrap();
    value_width::validate(
        &actual.source,
        actual.widths.widths().unwrap(),
        actual.widths.incoming().unwrap(),
    )
    .unwrap();
    for local in &output.locals {
        assert!(
            local
                .registers
                .iter()
                .all(|&reg| actual.widths.width(reg).bits() <= local.width.bits())
        );
    }
}

#[test]
fn compound_counter_display_names_preserve_raw_ranking_and_storage_snapshot() {
    use crate::ir::IrInstruction;
    let r = |n| Expr::Register(Reg(n));
    let b = |op, a, z| Expr::binary(op, a, z);
    let set = |n, value| Assignment {
        destination: Reg(n).into(),
        value,
    };
    let ins = |address, assignments, control| IrInstruction {
        address,
        size: 1,
        assignments,
        control,
    };
    let source = Program::new(
        0,
        3,
        vec![
            ins(0, vec![set(2, Expr::Const(0))], Control::Next),
            ins(
                1,
                vec![],
                Control::Branch {
                    condition: b(
                        BinaryOp::Or,
                        b(BinaryOp::Eq, r(2), Expr::Const(8)),
                        b(BinaryOp::Eq, r(0), r(2)),
                    ),
                    target: 3,
                },
            ),
            ins(
                2,
                vec![
                    Assignment {
                        destination: Place::Memory {
                            address: b(BinaryOp::Add, r(1), r(2)),
                            width: Width::U8,
                        },
                        value: r(2),
                    },
                    set(2, b(BinaryOp::Add, r(2), Expr::Const(1))),
                ],
                Control::Jump(1),
            ),
            ins(3, vec![], Control::Return(r(2))),
        ],
    )
    .unwrap();
    for compact_memory in [false, true] {
        let raw = emit_readable(
            &source,
            EmissionContext::with_storage_provenance(ReadableOptions {
                stack_register: None,
                compact_memory,
                ..ReadableOptions::default()
            }),
        )
        .unwrap();
        assert!(
            raw.locals
                .iter()
                .any(|local| local.role == Some(ValueRole::Counter))
        );
        if compact_memory {
            assert!(
                raw.locals
                    .iter()
                    .any(|local| local.role == Some(ValueRole::Counter)
                        && local.name.starts_with("accumulator")),
                "{:?}",
                raw.locals
            );
        }
        let raw_cost = render_cost(&raw);
        let presented = finish(raw.clone());
        assert_eq!(render_cost(&presented), raw_cost);
        assert_eq!(presented.parameters, raw.parameters);
        assert_eq!(presented.locals.len(), raw.locals.len());
        for (old, new) in raw.locals.iter().zip(&presented.locals) {
            assert_eq!(old.registers, new.registers);
            assert_eq!(old.width, new.width);
            assert_eq!(old.signed_width, new.signed_width);
            assert_eq!(old.address_width, new.address_width);
            assert_eq!(old.role, new.role);
            if old.role == Some(ValueRole::Counter) && old.name.starts_with("accumulator") {
                assert!(new.name.starts_with("counter"));
                assert!(presented.code.contains(&new.name));
            }
        }
        assert_eq!(finish(presented.clone()).code, presented.code);
        match (&raw.storage_provenance, &presented.storage_provenance) {
            (StorageProvenance::Captured(a), StorageProvenance::Captured(b)) => {
                assert!(Arc::ptr_eq(a, b))
            }
            _ => panic!("identical selected storage snapshot required"),
        }
    }
}
