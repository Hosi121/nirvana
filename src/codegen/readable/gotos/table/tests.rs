use super::*;
use crate::model::ir::IrInstruction;
use Transfer::*;

fn sample() -> Vec<IrInstruction> {
    let mut code = vec![];
    let mut push = |control| {
        code.push(IrInstruction {
            address: code.len() as u64,
            size: 1,
            assignments: vec![],
            control,
        })
    };
    push(Control::Jump(1));
    for i in 0..3 {
        push(Control::Branch {
            condition: Expr::binary(BinaryOp::Eq, Expr::Register(Reg(0)), Expr::Const(11 + i)),
            target: 5 + i,
        });
    }
    push(Control::Return(Expr::Register(Reg(0))));
    push(Control::Branch {
        condition: Expr::Register(Reg(1)),
        target: 6,
    });
    push(Control::Return(Expr::Const(11)));
    push(Control::Jump(5));
    code
}

fn recognize(code: Vec<IrInstruction>) -> Option<Switch> {
    use Event::*;
    let program = Program::new(0, 2, code).unwrap();
    let b = |pc| program.cfg().block_at(pc).unwrap();
    // b5's implicit edge keeps b6 in the same stretch. b7 jumps into
    // that stretch, so b5 needs a label even after it becomes a case.
    let events = (0..8).map(|n| Block(b(n))).collect::<Vec<_>>();
    let targets = |id| {
        let i = program.cfg().block(id).start;
        match i {
            0 => vec![b(1)],
            1..=3 => vec![b(i + 4), b(i + 1)],
            5 => vec![b(6), b(6)],
            7 => vec![b(5)],
            _ => vec![],
        }
    };
    let transfer = |from: BlockId, to: BlockId| {
        if from.index() + 1 == to.index() {
            Fallthrough
        } else {
            Goto(to)
        }
    };
    recover(&program, &events, b(0), &targets, &transfer).map(|choices| choices.primary)
}

#[test]
fn cases_move_only_whole_chains_and_preserve_retained_incoming_edges() {
    let plan = recognize(sample()).unwrap();
    assert_eq!(plan.selector, Reg(0));
    assert_eq!((plan.first, plan.end), (1, 5));
    assert_eq!(
        plan.cases,
        BTreeMap::from([(1, vec![11]), (3, vec![13]), (4, vec![])])
    );
    assert_eq!(plan.jumps.len(), 1);
    assert_eq!((plan.jumps[0].0, plan.jumps[0].1.index()), (12, 6));
    let order = plan
        .events
        .iter()
        .map(|&e| {
            if let Event::Block(b) = e {
                b.index()
            } else {
                panic!()
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(order, [0, 5, 6, 7, 4]);
    assert_eq!(
        plan.omit_labels
            .iter()
            .map(|b| b.index())
            .collect::<Vec<_>>(),
        [7]
    );
}

#[test]
fn mutable_different_or_duplicate_guards_are_not_a_dispatch() {
    for value in [
        Expr::Register(Reg(1)),
        Expr::load(Expr::Register(Reg(0)), Width::U64),
        Expr::Const(0),
    ] {
        let mut code = sample();
        code[2].control = Control::Branch {
            condition: Expr::binary(BinaryOp::Eq, value, Expr::Const(12)),
            target: 6,
        };
        assert!(recognize(code).is_none());
    }
    let mut code = sample();
    code[2].control = Control::Branch {
        condition: Expr::binary(BinaryOp::Eq, Expr::Register(Reg(0)), Expr::Const(11)),
        target: 6,
    };
    assert!(recognize(code).is_none());
    let mut code = sample();
    code[3].assignments.push(Assignment {
        destination: Reg(1).into(),
        value: Expr::Const(5),
    });
    assert!(recognize(code).is_none());
    let mut code = sample();
    code[4].control = Control::Return(Expr::Register(Reg(1)));
    assert!(recognize(code).is_none());
}

#[test]
fn a_break_holds_the_following_case_next_to_its_loop() {
    use Event::*;
    let p = Program::new(0, 2, sample()).unwrap();
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let events = [
        Open(b(5)),
        Block(b(5)),
        Block(b(7)),
        Close(b(5)),
        Block(b(6)),
        Block(b(4)),
    ];
    let routes = BTreeMap::from([
        (b(5), vec![(b(6), Break), (b(7), Fallthrough)]),
        (b(7), vec![(b(5), Fallthrough)]),
    ]);
    assert_eq!(cuts(&events, &routes), Some(BTreeSet::from([0, 5, 6])));
}

#[test]
fn a_shared_tail_follows_the_switch_but_nested_loops_keep_their_own_exits() {
    use Event::*;
    let p = Program::new(0, 2, sample()).unwrap();
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let make = || Switch {
        dispatch: 0,
        first: 0,
        end: 9,
        selector: Reg(0),
        events: vec![
            Block(b(0)),
            Block(b(1)),
            Block(b(2)),
            Open(b(3)),
            Block(b(3)),
            Close(b(3)),
            Block(b(4)),
            Block(b(5)),
            Block(b(6)),
            Block(b(7)),
        ],
        cases: BTreeMap::from([(0, vec![11]), (3, vec![12]), (7, vec![13]), (8, vec![])]),
        jumps: vec![],
        omit_labels: BTreeSet::new(),
        exits: BTreeMap::new(),
        after_loops: BTreeMap::new(),
    };
    let mut routes = BTreeMap::from([
        (b(0), vec![(b(1), Fallthrough)]),
        (b(1), vec![(b(2), Fallthrough)]),
        (b(2), vec![]),
        (b(3), vec![(b(1), Goto(b(1))), (b(4), Break)]),
        (b(4), vec![(b(1), Goto(b(1)))]),
        (b(5), vec![(b(1), Goto(b(1)))]),
        (b(6), vec![]),
        (b(7), vec![(b(1), Goto(b(1)))]),
    ]);
    let mut plan = make();
    plan.share_follow(&routes, b(0));
    assert_eq!(plan.end, 7);
    assert_eq!(plan.events[7..], [Block(b(1)), Block(b(2)), Block(b(7))]);
    assert_eq!(plan.cases.keys().copied().collect::<Vec<_>>(), [0, 1, 5, 6]);
    assert_eq!(
        plan.exits,
        BTreeMap::from([
            ((b(0), b(1)), Break),
            ((b(4), b(1)), Break),
            ((b(5), b(1)), Break)
        ])
    );
    assert!(!plan.omit_labels.contains(&b(1)));

    // Neither a loop break entering the middle nor a fallthrough out
    // of the chosen range may be rerouted by moving a case suffix.
    for (src, dst, kind) in [(3, 2, Break), (2, 3, Fallthrough)] {
        let mut invalid = routes.clone();
        invalid.get_mut(&b(src)).unwrap().push((b(dst), kind));
        let mut fallback = make();
        fallback.share_follow(&invalid, b(0));
        assert_eq!(fallback.events, make().events);
        assert!(fallback.exits.is_empty());
    }
    routes.get_mut(&b(3)).unwrap().remove(0);
    routes.get_mut(&b(7)).unwrap().clear();
    let mut plan = make();
    plan.share_follow(&routes, b(0));
    assert!(plan.omit_labels.contains(&b(1)));
}

#[test]
fn a_common_result_assignment_and_its_writeback_can_both_follow_the_switch() {
    use Event::Block;
    let mut code = sample();
    code.push(IrInstruction {
        address: 8,
        size: 1,
        assignments: vec![],
        control: Control::Return(Expr::Const(0)),
    });
    let p = Program::new(0, 2, code).unwrap();
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let make = || Switch {
        dispatch: 0,
        first: 0,
        end: 9,
        selector: Reg(0),
        events: (0..9).map(|i| Block(b(i))).collect(),
        cases: [0, 2, 4, 5, 6, 7, 8]
            .into_iter()
            .map(|i| (i, if i == 8 { vec![] } else { vec![i as u64] }))
            .collect(),
        jumps: vec![],
        omit_labels: BTreeSet::new(),
        exits: BTreeMap::new(),
        after_loops: BTreeMap::new(),
    };
    let goto = |i| (b(i), Goto(b(i)));
    let mut routes = BTreeMap::from([
        (b(0), vec![(b(1), Fallthrough)]),
        (b(1), vec![goto(3)]),
        (b(2), vec![(b(3), Fallthrough)]),
        (b(3), vec![]),
        (b(4), vec![goto(1), goto(3)]),
        (b(5), vec![goto(1), goto(3)]),
        (b(6), vec![goto(1)]),
        (b(7), vec![goto(1)]),
        (b(8), vec![]),
    ]);
    let mut plan = make();
    plan.share_follow(&routes, b(0));
    assert_eq!(plan.end, 7);
    assert_eq!(plan.events[7..], [Block(b(1)), Block(b(3))]);
    assert_eq!(plan.exits[&(b(0), b(1))], Break);
    assert_eq!(plan.exits[&(b(1), b(3))], Fallthrough);
    assert_eq!(plan.exits[&(b(2), b(3))], Goto(b(3)));
    // The other predecessors of a writeback can be entirely outside
    // the switch after the common assignment has been pulled out.
    routes.insert(b(4), vec![goto(1)]);
    routes.insert(b(5), vec![goto(1)]);
    let mut sparse = make();
    sparse.share_follow(&routes, b(0));
    assert_eq!(sparse.events, plan.events);
    assert_eq!(sparse.exits, plan.exits);

    // An edge back to the primary tail would introduce an orphan break.
    routes.insert(b(3), vec![goto(1)]);
    let mut fallback = make();
    fallback.share_follow(&routes, b(0));
    assert_eq!(fallback.end, 8);
    assert_eq!(fallback.events[8], Block(b(1)));
}

#[test]
fn validate_final_cases_incoming_labels_and_actual_lexical_transfers() {
    use Event::Block;
    let p = Program::new(0, 2, sample()).unwrap();
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let original = (0..8).map(|pc| Block(b(pc))).collect::<Vec<_>>();
    let edges = |i: u64, j: u64| (b(j), if j == i + 1 { Fallthrough } else { Goto(b(j)) });
    let routes = BTreeMap::from([
        (b(0), vec![edges(0, 1)]),
        (b(1), vec![edges(1, 5), edges(1, 2)]),
        (b(2), vec![edges(2, 6), edges(2, 3)]),
        (b(3), vec![edges(3, 7), edges(3, 4)]),
        (b(4), vec![]),
        (b(5), vec![edges(5, 6), edges(5, 6)]),
        (b(6), vec![]),
        (b(7), vec![edges(7, 5)]),
    ]);
    let labels = BTreeSet::from([b(0), b(5), b(6), b(7)]);
    let checked = |plan: &Switch| plan.check(&p, &original, 4, &routes, &labels).is_some();
    assert!(checked(&recognize(sample()).unwrap()));
    for i in 0..8 {
        let mut bad = recognize(sample()).unwrap();
        match i {
            0 => bad.selector = Reg(1),
            1 => bad.jumps[0].1 = b(7),
            2 => {
                bad.omit_labels.insert(b(5));
            }
            3 => {
                bad.cases.get_mut(&1).unwrap()[0] = 13;
            }
            4 => {
                bad.exits.insert((b(7), b(5)), Break);
            }
            5 => {
                bad.exits.insert((b(7), b(5)), Fallthrough);
            }
            6 => {
                bad.exits.insert((b(1), b(5)), Goto(b(5)));
            }
            _ => bad.events[2] = Block(b(7)),
        }
        assert!(!checked(&bad), "mutation {i}");
    }
}

#[test]
fn only_the_outermost_case_loop_can_expose_a_switch_break() {
    use Event::*;
    let mut code = sample();
    code[5].control = Control::Branch {
        condition: Expr::Register(Reg(1)),
        target: 8,
    };
    code[6].control = Control::Branch {
        condition: Expr::Register(Reg(1)),
        target: 6,
    };
    code.push(IrInstruction {
        address: 8,
        size: 1,
        assignments: vec![],
        control: Control::Return(Expr::Const(0)),
    });
    let p = Program::new(0, 2, code).unwrap();
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let original = (0..9).map(|pc| Block(b(pc))).collect::<Vec<_>>();
    let mut plan = Switch {
        dispatch: 0,
        first: 1,
        end: 9,
        selector: Reg(0),
        events: vec![
            Block(b(0)),
            Open(b(5)),
            Block(b(5)),
            Open(b(6)),
            Block(b(6)),
            Close(b(6)),
            Block(b(7)),
            Close(b(5)),
            Block(b(4)),
            Block(b(8)),
        ],
        cases: BTreeMap::from([(1, vec![11]), (8, vec![])]),
        jumps: vec![(12, b(6)), (13, b(7))],
        omit_labels: BTreeSet::new(),
        exits: BTreeMap::new(),
        after_loops: BTreeMap::new(),
    };
    let goto = |pc| (b(pc), Goto(b(pc)));
    let routes = BTreeMap::from([
        (b(0), vec![(b(1), Fallthrough)]),
        (b(1), vec![goto(5), (b(2), Fallthrough)]),
        (b(2), vec![goto(6), (b(3), Fallthrough)]),
        (b(3), vec![goto(7), (b(4), Fallthrough)]),
        (b(4), vec![]),
        (b(5), vec![goto(8), (b(6), Fallthrough)]),
        (b(6), vec![(b(6), Continue), (b(7), Break)]),
        (b(7), vec![(b(5), Continue)]),
        (b(8), vec![]),
    ]);
    let labels = BTreeSet::from([b(0), b(5), b(6), b(7), b(8)]);
    let checked = |plan: &Switch| plan.check(&p, &original, 4, &routes, &labels);
    assert_eq!(checked(&plan), Some(BTreeMap::from([(b(5), b(8))])));
    // The transfer is still inside loop 5 until the entire loop is outlined.
    plan.exits.insert((b(5), b(8)), Break);
    assert!(checked(&plan).is_none());
}

#[test]
fn exchanging_two_result_blocks_must_restore_every_former_switch_break() {
    use Event::*;
    let mut code = sample();
    code.truncate(5);
    for (i, pc) in [5, 7, 9].into_iter().enumerate() {
        let Control::Branch { target, .. } = &mut code[1 + i].control else {
            unreachable!()
        };
        *target = pc;
    }
    let test = || Control::Branch {
        condition: Expr::Register(Reg(1)),
        target: 11,
    };
    for control in [
        test(),
        Control::Jump(5),
        test(),
        Control::Jump(7),
        Control::Jump(10),
        Control::Jump(12),
        Control::Jump(12),
        Control::Return(Expr::Const(0)),
    ] {
        code.push(IrInstruction {
            address: code.len() as u64,
            size: 1,
            assignments: vec![],
            control,
        });
    }
    let program = Program::new(0, 2, code).unwrap();
    let b = |pc| program.cfg().block_at(pc).unwrap();
    let original = (0..13).map(|pc| Block(b(pc))).collect::<Vec<_>>();
    let goto = |pc| (b(pc), Goto(b(pc)));
    let next = |pc| (b(pc), Fallthrough);
    let routes = BTreeMap::from([
        (b(0), vec![next(1)]),
        (b(1), vec![goto(5), next(2)]),
        (b(2), vec![goto(7), next(3)]),
        (b(3), vec![goto(9), next(4)]),
        (b(4), vec![]),
        (b(5), vec![goto(11), next(6)]),
        (b(6), vec![(b(5), Continue)]),
        (b(7), vec![goto(11), next(8)]),
        (b(8), vec![(b(7), Continue)]),
        (b(9), vec![next(10)]),
        (b(10), vec![goto(12)]),
        (b(11), vec![goto(12)]),
        (b(12), vec![]),
    ]);
    let labels = BTreeSet::from([b(0), b(5), b(7), b(9), b(10), b(11), b(12)]);
    let checked = |plan: &Switch| plan.check(&program, &original, 4, &routes, &labels);
    let mut plan = Switch {
        dispatch: 0,
        first: 1,
        end: 11,
        selector: Reg(0),
        events: vec![
            Block(b(0)),
            Open(b(5)),
            Block(b(5)),
            Block(b(6)),
            Close(b(5)),
            Open(b(7)),
            Block(b(7)),
            Block(b(8)),
            Close(b(7)),
            Block(b(9)),
            Block(b(4)),
            Block(b(10)),
            Block(b(12)),
            Block(b(11)),
        ],
        cases: BTreeMap::from([(1, vec![11]), (5, vec![12]), (9, vec![13]), (10, vec![])]),
        jumps: vec![],
        omit_labels: BTreeSet::from([b(10)]),
        exits: BTreeMap::from([((b(9), b(10)), Break), ((b(10), b(12)), Fallthrough)]),
        after_loops: BTreeMap::new(),
    };
    plan.after_loops = checked(&plan).unwrap();
    assert_eq!(
        plan.after_loops,
        BTreeMap::from([(b(5), b(10)), (b(7), b(10))])
    );
    let mut other = plan.sibling(&routes, b(0)).unwrap();
    assert_eq!(
        checked(&other),
        Some(BTreeMap::from([(b(5), b(11)), (b(7), b(11))]))
    );
    assert_eq!(
        other.events[11..],
        [Block(b(11)), Block(b(12)), Block(b(10))]
    );
    assert_eq!(other.exits[&(b(9), b(10))], Goto(b(10)));
    other.exits.insert((b(9), b(10)), Break);
    assert!(checked(&other).is_none());
    other.exits.insert((b(9), b(10)), Goto(b(10)));
    other.omit_labels.insert(b(10));
    assert!(checked(&other).is_none());
    assert!(plan.sibling(&routes, b(11)).is_none());
    let mut weak = routes.clone();
    weak.insert(b(7), vec![goto(10), next(8)]);
    assert!(plan.sibling(&weak, b(0)).is_none());
    weak.insert(b(11), vec![goto(10)]);
    assert!(plan.sibling(&weak, b(0)).is_none());
}
