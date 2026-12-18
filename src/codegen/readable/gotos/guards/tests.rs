use super::*;
use crate::model::ir::IrInstruction;

fn sample(condition: Expr, n: usize) -> Program {
    let ins = |address, assignments, control| IrInstruction {
        address,
        size: 1,
        assignments,
        control,
    };
    Program::new(
        0,
        2,
        vec![
            ins(
                0,
                vec![],
                Control::Branch {
                    condition,
                    target: 2,
                },
            ),
            ins(
                1,
                vec![
                    Assignment {
                        destination: Reg(1).into(),
                        value: Expr::Const(5)
                    };
                    n
                ],
                Control::Jump(2),
            ),
            ins(2, vec![], Control::Return(Expr::Register(Reg(1)))),
        ],
    )
    .unwrap()
}

#[test]
fn skip_only_the_exact_single_entry_body_and_keep_both_polarities() {
    let p = sample(Expr::Register(Reg(0)), 1);
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let [a, body, join] = [b(0), b(1), b(2)];
    let events = [Event::Block(a), Event::Block(body), Event::Block(join)];
    let unique = BTreeMap::from([(join, 1)]);
    let mut layout = Layout {
        entry: a,
        events: &events,
        switch: None,
        incoming: &unique,
        labels: &BTreeSet::from([join]),
    };
    let transfer = |_, dst| {
        if dst == join {
            Transfer::Goto(join)
        } else {
            Transfer::Fallthrough
        }
    };
    let targets = |_| vec![join, body];
    let check =
        |layout: &Layout<'_>, p: &Program| layout.guards(p, &targets, &transfer).start.is_empty();
    let guard = layout.guards(&p, &targets, &transfer);
    assert_eq!(
        guard.start,
        BTreeMap::from([(
            a,
            Predicate {
                tests: vec![(a, true)],
                jump: None
            }
        )])
    );
    assert_eq!(guard.end, BTreeMap::from([(2, 1)]));
    let opposite = layout.guards(&p, &|_| vec![body, join], &transfer);
    assert_eq!(
        opposite.start,
        BTreeMap::from([(
            a,
            Predicate {
                tests: vec![(a, false)],
                jump: None
            }
        )])
    );
    assert!(check(&layout, &sample(Expr::Register(Reg(0)), 24)));
    let load = Expr::load(Expr::Register(Reg(0)), Width::U8);
    assert!(check(
        &layout,
        &sample(Expr::binary(BinaryOp::Eq, load.clone(), load), 1)
    ));
    let crossing = [
        Event::Block(a),
        Event::Block(body),
        Event::Close(a),
        Event::Block(join),
    ];
    layout.events = &crossing;
    assert!(check(&layout, &p));
    layout.events = &events;
    layout.entry = join;
    assert!(check(&layout, &p));
    layout.entry = a;
    let shared = BTreeMap::from([(join, 2)]);
    layout.incoming = &shared;
    let retained = layout.guards(&p, &targets, &transfer);
    assert_eq!(retained.start, guard.start);
    assert!(retained.unreferenced.is_empty());
    assert_eq!(guard.unreferenced, BTreeSet::from([join]));
    layout.incoming = &unique;
    let labels = BTreeSet::from([body, join]);
    layout.labels = &labels;
    assert!(check(&layout, &p));
}

#[test]
fn move_a_private_return_but_preserve_shared_or_implicitly_entered_code() {
    let p = Program::new(
        0,
        2,
        [
            Control::Jump(2),
            Control::Return(Expr::Const(9)),
            Control::Branch {
                condition: Expr::Register(Reg(0)),
                target: 1,
            },
            Control::Return(Expr::Const(7)),
        ]
        .into_iter()
        .enumerate()
        .map(|(pc, control)| IrInstruction {
            address: pc as u64,
            size: 1,
            assignments: vec![],
            control,
        })
        .collect(),
    )
    .unwrap();
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let events = (0..4).map(|i| Event::Block(b(i))).collect::<Vec<_>>();
    let plan = |events: &[Event], explicit: usize, implicit: bool, backwards: bool| {
        Layout {
            events,
            entry: b(0),
            switch: None,
            incoming: &BTreeMap::from([(b(1), explicit), (b(2), 1)]),
            labels: &BTreeSet::from([b(1), b(2)]),
        }
        .guards(
            &p,
            &|id| {
                if id == b(0) {
                    if implicit { vec![b(1)] } else { vec![b(2)] }
                } else if id == b(2) {
                    if backwards {
                        vec![b(3), b(1)]
                    } else {
                        vec![b(1), b(3)]
                    }
                } else {
                    vec![]
                }
            },
            &|id, dst| {
                if (id == b(0) && implicit) || dst == b(3) {
                    Transfer::Fallthrough
                } else {
                    Transfer::Goto(dst)
                }
            },
        )
    };
    for inverted in [false, true] {
        let result = plan(&events, 1, false, inverted);
        assert_eq!(result.hidden, BTreeSet::from([b(1)]));
        assert_eq!(
            result.arms[&b(2)],
            private::Arm {
                block: b(1),
                invert: inverted,
                jump: None
            }
        );
    }
    assert!(plan(&events, 2, false, false).hidden.is_empty());
    assert!(plan(&events, 1, true, false).hidden.is_empty());
    let nested = [
        events[0],
        Event::Open(b(1)),
        events[1],
        Event::Close(b(1)),
        events[2],
        events[3],
    ];
    assert!(plan(&nested, 1, false, false).hidden.is_empty());
}

#[test]
fn combine_only_uninterrupted_tests_with_the_same_destination() {
    let sample = |with_store: bool| {
        Program::new(
            0,
            2,
            (0..5)
                .map(|address| {
                    let control = match address {
                        0..=2 => Control::Branch {
                            condition: Expr::Register(Reg(address as usize % 2)),
                            target: 4,
                        },
                        3 => Control::Jump(4),
                        _ => Control::Return(Expr::Register(Reg(0))),
                    };
                    IrInstruction {
                        address,
                        size: 1,
                        control,
                        assignments: if address == 1 && with_store {
                            vec![Assignment {
                                destination: Reg(1).into(),
                                value: Expr::Const(1),
                            }]
                        } else {
                            vec![]
                        },
                    }
                })
                .collect(),
        )
        .unwrap()
    };
    let p = sample(false);
    let b = |pc| p.cfg().block_at(pc).unwrap();
    let join = b(4);
    let events = (0..5).map(|i| Event::Block(b(i))).collect::<Vec<_>>();
    let count = BTreeMap::from([(join, 3)]);
    let mut layout = Layout {
        entry: b(0),
        events: &events,
        switch: None,
        labels: &BTreeSet::from([join]),
        incoming: &count,
    };
    let targets = |id| match id {
        x if x == b(0) => vec![join, b(1)],
        x if x == b(1) => vec![b(2), join],
        x if x == b(2) => vec![join, b(3)],
        x if x == b(3) => vec![join],
        _ => vec![],
    };
    let transfer = |from, to| {
        if to == join && from != b(3) {
            Transfer::Goto(join)
        } else {
            Transfer::Fallthrough
        }
    };
    let folded = layout.guards(&p, &targets, &transfer);
    let tests = vec![(b(0), true), (b(1), false), (b(2), true)];
    assert_eq!(
        folded.start[&b(0)],
        Predicate {
            tests: tests.clone(),
            jump: None
        }
    );
    assert_eq!(folded.hidden, BTreeSet::from([b(1), b(2)]));
    assert_eq!(folded.unreferenced, BTreeSet::from([join]));
    assert_eq!(folded.end, BTreeMap::from([(4, 1)]));

    let with_store = layout.guards(&sample(true), &targets, &transfer);
    assert!(!with_store.hidden.contains(&b(1)));
    assert_eq!(with_store.end, BTreeMap::from([(4, 2)]));
    assert_eq!(with_store.start[&b(0)].tests, vec![(b(0), true)]);
    assert_eq!(
        with_store.start[&b(1)].tests,
        vec![(b(1), false), (b(2), true)]
    );
    assert_eq!(with_store.unreferenced, BTreeSet::from([join]));
    let labels = BTreeSet::from([b(1), join]);
    layout.labels = &labels;
    let shared = layout.guards(&p, &targets, &transfer);
    assert!(!shared.hidden.contains(&b(1)));
    assert!(shared.unreferenced.is_empty());

    // An explicit edge entering the body prevents placing braces around it.
    // The combined jump must still target the original label.
    let labels = BTreeSet::from([b(3), join]);
    layout.labels = &labels;
    let jump = layout.guards(&p, &targets, &transfer);
    assert_eq!(
        jump.start[&b(0)],
        Predicate {
            tests,
            jump: Some(join)
        }
    );
    assert!(jump.unreferenced.is_empty());
    assert!(jump.end.is_empty());
    let assigned = layout.guards(&sample(true), &targets, &transfer);
    assert!(!assigned.hidden.contains(&b(1)));
    assert!(!assigned.start.contains_key(&b(0)));
    assert_eq!(assigned.start[&b(1)].jump, Some(join));
}
