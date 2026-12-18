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
    assert_eq!(guard.start, BTreeMap::from([(a, true)]));
    assert_eq!(guard.end, BTreeSet::from([2]));
    let opposite = layout.guards(&p, &|_| vec![body, join], &transfer);
    assert_eq!(opposite.start, BTreeMap::from([(a, false)]));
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
    assert!(check(&layout, &p));
    layout.incoming = &unique;
    let labels = BTreeSet::from([body, join]);
    layout.labels = &labels;
    assert!(check(&layout, &p));
}
