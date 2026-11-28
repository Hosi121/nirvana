use super::*;
use nirvana::ir::UnaryOp;
use nirvana::value_role::{infer_names, infer_with_arithmetic};

fn count(value: Expr) -> Expr {
    Expr::unary(UnaryOp::PopulationCount, value)
}
fn names(nodes: &[Node]) -> BTreeMap<usize, ValueRole> {
    infer_names(nodes, |reg| Some(reg.0))
}

#[test]
fn semantic_result_names_are_confined_to_final_naming() {
    let nodes = [step(vec![set(0, count(r(50)))]), Node::Return(r(0))];
    assert_eq!(names(&nodes), BTreeMap::from([(0, ValueRole::BitCount)]));
    assert!(infer(&nodes, |reg| Some(reg.0)).is_empty());
    assert!(infer_with_arithmetic(&nodes, |reg| Some(reg.0)).is_empty());
    assert_eq!(ValueRole::BitCount.stem(), "bit_count");
    let divisions = [step(vec![set(0, quotient(r(50)))]), Node::Return(r(0))];
    assert_eq!(names(&divisions), arithmetic(&divisions));
}

#[test]
fn incoming_alias_reads_and_conditional_first_writes_cannot_name_a_slot() {
    let mapping = |reg: Reg| Some(if reg.0 == 10 { 0 } else { reg.0 });
    for prefix in [
        vec![step(vec![set(10, count(r(0)))])],
        vec![step(vec![set(50, r(0)), set(10, count(r(50)))])],
        vec![step(vec![
            Assignment {
                destination: Place::Memory {
                    address: r(0),
                    width: Width::U8,
                },
                value: c(0),
            },
            set(10, count(r(50))),
        ])],
        vec![Node::Evaluate(r(0)), step(vec![set(0, count(r(50)))])],
        vec![Node::If {
            condition: r(50),
            taken: vec![step(vec![set(0, count(r(51)))])],
            not_taken: vec![],
        }],
    ] {
        assert_ne!(
            infer_names(&prefix, mapping).get(&0),
            Some(&ValueRole::BitCount)
        );
    }
    let valid = [step(vec![set(10, count(r(50))), set(0, r(10))])];
    assert_eq!(
        infer_names(&valid, mapping).get(&0),
        Some(&ValueRole::BitCount)
    );
}

#[test]
fn straight_line_evaluations_preserve_count_initialization_but_control_does_not() {
    for prefix in [
        Node::Evaluate(c(0)),
        Node::Evaluate(Expr::load(r(51), Width::U8)),
    ] {
        let nodes = [prefix, step(vec![set(0, count(r(50)))]), Node::Return(r(0))];
        assert_eq!(names(&nodes).get(&0), Some(&ValueRole::BitCount));
        assert_ne!(
            infer_with_arithmetic(&nodes, |reg| Some(reg.0)).get(&0),
            Some(&ValueRole::BitCount)
        );
    }
    let nodes = [
        Node::If {
            condition: r(51),
            taken: vec![],
            not_taken: vec![],
        },
        step(vec![set(0, count(r(50)))]),
        Node::Return(r(0)),
    ];
    assert_ne!(names(&nodes).get(&0), Some(&ValueRole::BitCount));
}

#[test]
fn every_slot_definition_must_remain_a_count_or_same_slot_copy() {
    let mapping = |reg: Reg| Some(if reg.0 == 10 { 0 } else { reg.0 });
    let init = step(vec![set(0, count(r(50)))]);
    for bad in [
        c(0),
        r(51),
        quotient(r(51)),
        b(BinaryOp::Add, r(0), c(1)),
        b(BinaryOp::And, count(r(51)), c(63)),
    ] {
        let nodes = [
            init.clone(),
            Node::If {
                condition: r(52),
                taken: vec![step(vec![set(10, bad)])],
                not_taken: vec![],
            },
        ];
        assert_ne!(
            infer_names(&nodes, mapping).get(&0),
            Some(&ValueRole::BitCount)
        );
    }
    let valid = [
        init,
        Node::If {
            condition: r(52),
            taken: vec![step(vec![set(10, count(r(51)))])],
            not_taken: vec![step(vec![set(10, r(0))])],
        },
    ];
    assert_eq!(
        infer_names(&valid, mapping).get(&0),
        Some(&ValueRole::BitCount)
    );
}

#[test]
fn canonical_roles_and_conflicts_take_priority_over_count_names() {
    let initial = step(vec![set(0, count(r(50)))]);
    for tail in [
        vec![counted(1, 0)],
        vec![counted(1, 0), Node::Evaluate(Expr::load(r(0), Width::U8))],
        vec![
            Node::Evaluate(Expr::load(r(0), Width::U8)),
            Node::Return(r(0)),
        ],
    ] {
        let nodes = [vec![initial.clone()], tail].concat();
        assert_eq!(names(&nodes), arithmetic(&nodes));
        assert_ne!(names(&nodes).get(&0), Some(&ValueRole::BitCount));
    }
}

#[test]
fn optional_count_map_exhaustion_preserves_canonical_roles() {
    let mut maps = vec![step(vec![set(10, count(r(50)))]), counted(0, 2)];
    maps.extend((100..4300).map(|index| Node::Evaluate(r(index))));
    let old = arithmetic(&maps);
    assert_eq!(old.get(&0), Some(&ValueRole::Counter));
    assert_eq!(names(&maps), old);
}
