use super::*;
use nirvana::middle_ir::{ResultDestination as D, ResultKind as K};

fn count(value: Expr) -> Expr {
    Expr::unary(U::PopulationCount, value)
}

#[test]
fn a_result_definition_does_not_give_its_role_to_an_aliased_reload() {
    let source = one(
        vec![
            set(1, count(Expr::load(r(7), Width::U64))),
            store(r(6), Width::U64, r(4)),
            set(1, Expr::load(r(7), Width::U64)),
        ],
        Control::Return(r(1)),
    );
    let middle = Function::from_low(&source).unwrap();
    let origins = middle.result_origins().unwrap();
    assert!(std::ptr::eq(origins.function(), &middle));
    let [record] = origins.records() else {
        panic!()
    };
    assert_eq!(record.kind, K::PopulationCount);
    assert_eq!(record.origin.site.assignment, Some(0));
    assert!(record.direct && !record.conditional);
    let D::Register { register, version } = record.destination else {
        panic!()
    };
    assert_eq!(register, Reg(1));
    assert_eq!(Some(version), middle.ssa().blocks[0].points[0].definition);
    let registers = [0, 0, 0, 0, u64::MAX, 0, 4096, 4096];
    let expected = source
        .run_with_memory(&registers, 4096, &[3; 16], 4)
        .unwrap();
    assert_eq!(expected.status, nirvana::ir::RunStatus::Returned(u64::MAX));
    assert_eq!(
        middle
            .run_with_memory(&registers, 4096, &[3; 16], 4)
            .unwrap(),
        expected
    );
    assert_eq!(
        middle.lower().unwrap().instructions(),
        source.instructions()
    );
}

#[test]
fn equal_computations_in_distinct_assignments_keep_distinct_origins() {
    let source = one(
        vec![
            set(1, count(r(0))),
            set(2, count(r(0))),
            set(3, b(B::Add, count(r(0)), count(r(0)))),
        ],
        Control::Return(r(3)),
    );
    let middle = Function::from_low(&source).unwrap();
    let origins = middle.result_origins().unwrap();
    // The third RHS shares its two equal pure subexpressions inside one region.
    let [a, b, nested] = origins.records() else {
        panic!()
    };
    assert_ne!(a.value, b.value);
    assert_ne!(a.origin.site, b.origin.site);
    assert!(a.direct && b.direct && !nested.direct);
    assert_eq!(nested.origin.site.assignment, Some(2));
}

#[test]
fn lazy_results_addresses_and_store_values_retain_their_contexts() {
    let source = one(
        vec![
            set(1, Expr::select(r(0), count(r(2)), c(0))),
            set(3, b(B::Add, Expr::select(r(0), count(r(2)), c(0)), c(1))),
            store(
                count(r(4)),
                Width::U8,
                Expr::unary(U::CountLeadingZeros(Width::U16), r(5)),
            ),
        ],
        Control::Return(count(r(1))),
    );
    let middle = Function::from_low(&source).unwrap();
    let origins = middle.result_origins().unwrap();
    let [lazy, embedded, address, stored, returned] = origins.records() else {
        panic!()
    };
    assert!(lazy.direct && lazy.conditional);
    assert!(!embedded.direct && embedded.conditional);
    assert_eq!(address.destination, D::MemoryAddress);
    assert_eq!(address.origin.operand, nirvana::middle_ir::Operand::Address);
    assert!(address.direct && !address.conditional);
    assert_eq!(stored.destination, D::MemoryValue(Width::U8));
    assert_eq!(stored.kind, K::LeadingZeros(Width::U16));
    assert!(stored.direct && !stored.conditional);
    assert_eq!(returned.destination, D::Return);
}

#[test]
fn unreachable_operations_and_exhausted_views_do_not_produce_partial_facts() {
    let source = Program::new(
        0,
        8,
        vec![
            IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![],
                control: Control::Jump(2),
            },
            IrInstruction {
                address: 1,
                size: 1,
                assignments: vec![set(1, count(r(0)))],
                control: Control::Return(r(1)),
            },
            IrInstruction {
                address: 2,
                size: 1,
                assignments: vec![set(2, b(B::URem, r(0), c(3)))],
                control: Control::Return(r(2)),
            },
        ],
    )
    .unwrap();
    let middle = Function::from_low(&source).unwrap();
    let origins = middle.result_origins().unwrap();
    assert_eq!(origins.records().len(), 1);
    assert_eq!(origins.records()[0].kind, K::UnsignedRemainder);
    assert_eq!(origins.records()[0].origin.site.instruction, 2);
    let large = one(
        (0..4_097).map(|_| set(1, count(r(0)))).collect(),
        Control::Return(r(1)),
    );
    let middle = Function::from_low(&large).unwrap();
    assert!(matches!(
        middle.result_origins(),
        Err(nirvana::middle_ir::Error::Limit("result origins"))
    ));
}
