use super::*;
use crate::model::ir::Assignment;

fn r(n: usize) -> Expr {
    Expr::Register(Reg(n))
}
fn b(op: BinaryOp, a: Expr, z: Expr) -> Expr {
    Expr::binary(op, a, z)
}
fn set(n: usize, value: Expr) -> Node {
    Node::Step {
        address: 0,
        assignments: vec![Assignment {
            destination: Reg(n).into(),
            value,
        }],
    }
}
fn guard(condition: Expr) -> Node {
    Node::If {
        condition,
        taken: vec![Node::Break],
        not_taken: vec![],
    }
}
fn counted(condition: Expr) -> Vec<Node> {
    vec![Node::Loop(vec![
        guard(condition),
        set(0, b(BinaryOp::Add, r(0), Expr::Const(1))),
        Node::Continue,
    ])]
}
fn slots(reg: Reg) -> Option<usize> {
    (reg.0 < 4).then_some(reg.0)
}
fn comparison() -> Expr {
    b(BinaryOp::Eq, r(0), r(2))
}

#[test]
fn compound_guard_names_leave_canonical_allocation_roles_and_nodes_unchanged() {
    for op in [BinaryOp::And, BinaryOp::Or] {
        for wrapper in [None, Some(BinaryOp::Eq), Some(BinaryOp::Ne)] {
            let condition = b(op, comparison(), b(BinaryOp::Eq, r(1), Expr::Const(7)));
            let condition = wrapper.map_or_else(
                || condition.clone(),
                |op| b(op, condition.clone(), Expr::Const(0)),
            );
            let nodes = counted(condition);
            let original = nodes.clone();
            assert_eq!(infer(&nodes, slots).get(&0), Some(&ValueRole::Accumulator));
            assert_eq!(compound_counters(&nodes, slots), Some(BTreeSet::from([0])));
            assert_eq!(
                infer_names(&nodes, slots).get(&0),
                Some(&ValueRole::Accumulator)
            );
            assert_eq!(
                infer_with_arithmetic(&nodes, slots).get(&0),
                Some(&ValueRole::Accumulator)
            );
            assert_eq!(nodes, original);
        }
    }
}

#[test]
fn full_word_masks_parity_self_comparisons_and_conflicting_lifetimes_keep_old_names() {
    for condition in [
        b(BinaryOp::And, comparison(), Expr::Const(u64::MAX)),
        b(BinaryOp::Or, comparison(), r(1)),
        b(
            BinaryOp::Xor,
            comparison(),
            b(BinaryOp::Eq, r(1), Expr::Const(7)),
        ),
        b(
            BinaryOp::Or,
            b(BinaryOp::Eq, r(0), r(0)),
            b(BinaryOp::Eq, r(1), Expr::Const(7)),
        ),
    ] {
        assert!(
            compound_counters(&counted(condition), slots)
                .unwrap()
                .is_empty()
        );
    }
    let condition = b(
        BinaryOp::Or,
        comparison(),
        b(BinaryOp::Eq, r(1), Expr::Const(7)),
    );
    let mut conflict = counted(condition.clone());
    conflict.push(Node::Loop(vec![
        set(0, b(BinaryOp::Add, r(0), r(1))),
        Node::Continue,
    ]));
    assert!(compound_counters(&conflict, slots).unwrap().is_empty());
    let mut address = counted(condition);
    address.push(Node::Evaluate(Expr::load(
        r(0),
        crate::model::ir::Width::U8,
    )));
    assert!(compound_counters(&address, slots).unwrap().is_empty());
}

#[test]
fn captured_flags_are_followed_only_while_their_input_slots_are_current() {
    let condition = b(
        BinaryOp::Or,
        b(BinaryOp::Eq, r(3), Expr::Const(0)),
        b(BinaryOp::Eq, r(1), Expr::Const(7)),
    );
    let update = set(0, b(BinaryOp::Add, r(0), Expr::Const(1)));
    let flag = set(3, b(BinaryOp::Ult, r(0), r(2)));
    let fresh = vec![Node::Loop(vec![
        flag.clone(),
        guard(condition.clone()),
        update.clone(),
        Node::Continue,
    ])];
    let stale = vec![Node::Loop(vec![
        flag,
        update,
        guard(condition),
        Node::Continue,
    ])];
    assert_eq!(compound_counters(&fresh, slots), Some(BTreeSet::from([0])));
    assert!(compound_counters(&stale, slots).unwrap().is_empty());
}

#[test]
fn compound_name_budget_exhaustion_returns_no_partial_annotation() {
    let mut nodes = counted(b(
        BinaryOp::Or,
        comparison(),
        b(BinaryOp::Eq, r(1), Expr::Const(7)),
    ));
    for _ in 0..130 {
        nodes = vec![Node::Loop(nodes)];
    }
    assert!(compound_counters(&nodes, |_| panic!("preflight must precede callbacks")).is_none());
}
