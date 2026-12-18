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
    recover(&program, &events, b(0), &targets, &transfer)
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
