use crate::support::ir::{c, r};
use nirvana::{
    ir::{
        Assignment, BinaryOp as B, Control, Expr, IrInstruction, Place, Program, Reg, UnaryOp as U,
        Width,
    },
    stored_roles::StoredRoles,
    value_role::ValueRole as R,
};

fn set(n: usize, value: Expr) -> Assignment {
    Assignment {
        destination: Reg(n).into(),
        value,
    }
}
fn store(address: Expr, width: Width, value: Expr) -> Assignment {
    Assignment {
        destination: Place::Memory { address, width },
        value,
    }
}
fn count(value: Expr) -> Expr {
    Expr::unary(U::PopulationCount, value)
}
fn one(assignments: Vec<Assignment>, result: Expr) -> Program {
    Program::new(
        0,
        8,
        vec![IrInstruction {
            address: 0,
            size: 1,
            assignments,
            control: Control::Return(result),
        }],
    )
    .unwrap()
}

#[test]
fn unknown_alias_writes_keep_a_location_purpose_without_a_numeric_bound() {
    let source = one(
        vec![
            set(1, count(r(0))),
            store(r(7), Width::U64, r(1)),
            store(r(6), Width::U64, r(2)),
            set(3, Expr::load(r(7), Width::U64)),
            set(4, r(3)),
        ],
        r(4),
    );
    let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
    assert!(std::ptr::eq(roles.source(), &source));
    assert_eq!(roles.cells().len(), 1);
    assert_eq!(roles.cells()[0].stores, 1);
    assert_eq!(roles.unresolved_writes(), 1);
    assert_eq!(
        roles.group_role(&[Reg(1), Reg(3), Reg(4)]),
        Some(R::BitCount)
    );
    let registers = [u64::MAX, 0, u64::MAX, 0, 0, 0, 4096, 4096];
    assert_eq!(
        source
            .run_with_memory(&registers, 4096, &[0; 16], 4)
            .unwrap()
            .status,
        nirvana::ir::RunStatus::Returned(u64::MAX)
    );
    assert_eq!(
        nirvana::value_width::ValueWidths::analyze(&source).width(Reg(3)),
        Width::U64
    );
}

#[test]
fn explicit_other_and_overlapping_stores_cancel_the_cell_hint() {
    for replacement in [
        store(r(7), Width::U64, r(2)),
        store(Expr::binary(B::Add, r(7), c(3)), Width::U8, c(7)),
        store(r(7), Width::U32, r(1)),
        store(r(7), Width::U64, Expr::binary(B::UDiv, r(0), c(3))),
    ] {
        let source = one(
            vec![
                set(1, count(r(0))),
                store(r(7), Width::U64, r(1)),
                replacement,
                set(3, Expr::load(r(7), Width::U64)),
            ],
            r(3),
        );
        let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
        assert!(roles.cells().is_empty());
        assert_eq!(roles.role(Reg(3)), None);
    }
}

#[test]
fn ambiguous_reads_at_one_site_cannot_borrow_another_loads_location() {
    for expression in [
        Expr::select(
            r(5),
            Expr::load(r(7), Width::U64),
            Expr::load(r(6), Width::U64),
        ),
        Expr::load(Expr::load(r(7), Width::U64), Width::U64),
    ] {
        let source = one(
            vec![
                set(1, count(r(0))),
                store(r(7), Width::U64, r(1)),
                set(3, expression),
            ],
            r(3),
        );
        let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
        assert_eq!(roles.cells().len(), 1);
        assert_eq!(roles.role(Reg(3)), None);
    }
}

#[test]
fn quotient_remainder_and_zero_count_roles_share_the_same_store_and_copy_path() {
    for (expression, role) in [
        (Expr::binary(B::UDiv, r(0), c(3)), R::Quotient),
        (Expr::binary(B::SRem, r(0), c(3)), R::Remainder),
        (
            Expr::unary(U::CountLeadingZeros(Width::U32), r(0)),
            R::LeadingZeros,
        ),
        (
            Expr::unary(U::CountTrailingZeros(Width::U64), r(0)),
            R::TrailingZeros,
        ),
    ] {
        let source = one(
            vec![
                set(1, expression),
                set(2, r(1)),
                store(r(7), Width::U64, r(2)),
                set(3, Expr::load(r(7), Width::U64)),
            ],
            r(3),
        );
        let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
        assert_eq!(roles.group_role(&[Reg(1), Reg(2), Reg(3)]), Some(role));
        assert_eq!(roles.group_role(&[Reg(0), Reg(3)]), None);
    }
}

#[test]
fn cyclic_copy_phi_dependencies_and_initial_reads_remain_unclassified() {
    let source = Program::new(
        0,
        8,
        vec![
            IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![set(1, count(r(0)))],
                control: Control::Jump(1),
            },
            IrInstruction {
                address: 1,
                size: 1,
                assignments: vec![set(1, r(1))],
                control: Control::Branch {
                    condition: r(5),
                    target: 1,
                },
            },
            IrInstruction {
                address: 2,
                size: 1,
                assignments: vec![
                    store(r(7), Width::U64, r(1)),
                    set(3, Expr::load(r(7), Width::U64)),
                ],
                control: Control::Return(r(3)),
            },
        ],
    )
    .unwrap();
    let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
    assert!(roles.cells().is_empty());
    assert_eq!(roles.role(Reg(1)), None);
    let source = one(
        vec![
            store(r(6), Width::U64, r(1)),
            set(1, count(r(0))),
            store(r(7), Width::U64, r(1)),
        ],
        r(1),
    );
    assert_eq!(
        StoredRoles::analyze(&source, Reg(7)).unwrap().role(Reg(1)),
        None
    );
}

#[test]
fn wrapped_intervals_and_cell_limits_discard_the_whole_optional_view() {
    let source = one(
        vec![
            set(1, count(r(0))),
            store(
                Expr::binary(B::Add, r(7), c(i64::MAX as u64)),
                Width::U64,
                r(1),
            ),
        ],
        r(1),
    );
    assert!(StoredRoles::analyze(&source, Reg(7)).is_none());
    let mut assignments = vec![set(1, count(r(0)))];
    assignments
        .extend((0..4_097).map(|i| store(Expr::binary(B::Add, r(7), c(i * 8)), Width::U64, r(1))));
    assert!(StoredRoles::analyze(&one(assignments, r(1)), Reg(7)).is_none());
}

fn cell(offset: u64) -> Expr {
    Expr::binary(B::Add, r(7), c(offset))
}

#[test]
fn count_constants_and_repeated_spills_keep_anchored_purposes_and_wide_aliases() {
    let source = Program::new(
        0,
        8,
        vec![
            IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![],
                control: Control::Branch {
                    condition: r(0),
                    target: 2,
                },
            },
            IrInstruction {
                address: 1,
                size: 1,
                assignments: vec![store(r(7), Width::U64, c(64))],
                control: Control::Jump(3),
            },
            IrInstruction {
                address: 2,
                size: 1,
                assignments: vec![store(
                    r(7),
                    Width::U64,
                    Expr::unary(U::CountLeadingZeros(Width::U64), r(0)),
                )],
                control: Control::Jump(3),
            },
            IrInstruction {
                address: 3,
                size: 1,
                assignments: vec![
                    set(1, Expr::load(r(7), Width::U64)),
                    store(cell(8), Width::U64, r(1)),
                    store(r(6), Width::U64, c(u64::MAX)),
                    set(2, Expr::load(cell(8), Width::U64)),
                    store(cell(16), Width::U64, r(2)),
                    set(3, Expr::load(cell(16), Width::U64)),
                ],
                control: Control::Return(r(3)),
            },
        ],
    )
    .unwrap();
    let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
    assert_eq!(
        roles
            .cells()
            .iter()
            .map(|c| (c.location.offset, c.role, c.stores, c.anchor_round))
            .collect::<Vec<_>>(),
        [
            (0, R::LeadingZeros, 2, 0),
            (8, R::LeadingZeros, 1, 1),
            (16, R::LeadingZeros, 1, 2)
        ]
    );
    assert_eq!(
        roles.group_role(&[Reg(1), Reg(2), Reg(3)]),
        Some(R::LeadingZeros)
    );
    assert_eq!(roles.unresolved_writes(), 1);
    for input in [0, 1, u64::MAX] {
        let mut registers = [0; 8];
        registers[0] = input;
        registers[6] = 4104;
        registers[7] = 4096;
        assert_eq!(
            source
                .run_with_memory(&registers, 4096, &[0; 24], 8)
                .unwrap()
                .status,
            nirvana::ir::RunStatus::Returned(u64::MAX)
        );
    }
    assert_eq!(
        nirvana::value_width::ValueWidths::analyze(&source).width(Reg(3)),
        Width::U64
    );
}

#[test]
fn copy_cycles_and_constant_only_cells_acquire_no_self_supporting_purpose() {
    let source = one(
        vec![
            store(cell(32), Width::U64, count(r(0))),
            store(cell(0), Width::U64, Expr::load(cell(8), Width::U64)),
            store(cell(8), Width::U64, Expr::load(cell(0), Width::U64)),
            store(cell(16), Width::U64, c(0)),
            store(cell(16), Width::U64, c(64)),
            set(1, Expr::load(cell(0), Width::U64)),
            set(2, Expr::load(cell(8), Width::U64)),
            set(3, Expr::load(cell(16), Width::U64)),
        ],
        r(3),
    );
    let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
    assert_eq!(roles.cells().len(), 1);
    assert_eq!(roles.cells()[0].location.offset, 32);
    for r in [Reg(1), Reg(2), Reg(3)] {
        assert_eq!(roles.role(r), None);
    }
}

#[test]
fn conflicting_or_overlapping_stores_block_downstream_cell_names() {
    for replacement in [
        store(cell(0), Width::U64, c(65)),
        store(cell(0), Width::U64, Expr::binary(B::URem, r(0), c(3))),
        store(cell(1), Width::U8, c(0)),
    ] {
        let source = one(
            vec![
                store(cell(0), Width::U64, count(r(0))),
                replacement,
                store(cell(8), Width::U64, Expr::load(cell(0), Width::U64)),
                set(1, Expr::load(cell(8), Width::U64)),
            ],
            r(1),
        );
        let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
        assert!(roles.cells().is_empty());
        assert_eq!(roles.role(Reg(1)), None);
    }
}

#[test]
fn conflicting_unresolved_store_recipes_do_not_seed_each_other() {
    let source = one(
        vec![
            store(cell(32), Width::U64, count(r(0))),
            store(cell(0), Width::U64, count(r(0))),
            store(cell(0), Width::U64, Expr::load(cell(8), Width::U64)),
            store(cell(8), Width::U64, Expr::binary(B::URem, r(0), c(3))),
            store(cell(8), Width::U64, Expr::load(cell(0), Width::U64)),
            set(1, Expr::load(cell(0), Width::U64)),
            set(2, Expr::load(cell(8), Width::U64)),
        ],
        r(2),
    );
    let roles = StoredRoles::analyze(&source, Reg(7)).unwrap();
    assert_eq!(roles.cells().len(), 1);
    assert_eq!(roles.cells()[0].location.offset, 32);
    assert_eq!(roles.group_role(&[Reg(1), Reg(2)]), None);
}
