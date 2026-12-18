use super::*;
use crate::model::ir::IrInstruction;
use Expr::Const;

fn r(n: usize) -> Expr {
    Expr::Register(Reg(n))
}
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
fn addr(n: usize, k: u64) -> Expr {
    Expr::binary(Add, r(n), Const(k))
}
fn increment(x: Expr) -> Expr {
    Expr::binary(Add, x, Const(1))
}

#[test]
fn only_order_pure_register_packs() {
    let shifted = |base, amount| Expr::binary(Shl, base, Const(amount));
    let high = shifted(r(4), 8);
    let masked = Expr::binary(BinaryOp::And, high.clone(), Const(0xffff_ffff));
    assert!(is_byte_pack(&r(2), &masked));
    assert!(is_byte_pack(&r(2), &high));
    assert!(!is_byte_pack(&high, &r(2)));
    assert!(!is_byte_pack(&Expr::load(r(2), U8), &high));
    assert!(!is_byte_pack(&r(2), &shifted(Expr::load(r(4), U32), 8)));
    assert!(!is_byte_pack(&r(2), &shifted(r(4), 16)));
}

// Different registers and offsets from the real-world entry. Include copies
// and an unrelated result derived from the same live count.
fn fixture() -> Vec<IrInstruction> {
    vec![
        IrInstruction {
            address: 0,
            size: 1,
            assignments: vec![
                set(1, Expr::load(addr(0, 48), U64)),
                set(2, Expr::load(addr(0, 12), U32)),
                set(3, Expr::load(addr(0, 24), U32)),
                set(4, Expr::load(addr(1, 64), U64)),
                set(5, Expr::load(addr(1, 80), U32)),
                set(6, Expr::load(r(4), U8)),
                set(7, Expr::binary(Add, r(2), Const(8))),
                set(8, r(7)),
                set(9, Expr::binary(Sub, r(2), Const(5))),
                store(addr(0, 12), U32, r(8)),
                store(
                    addr(0, 24),
                    U32,
                    Expr::binary(Or, Expr::binary(Shl, r(3), Const(8)), r(6)),
                ),
                set(10, addr(1, 88)),
                set(11, increment(Expr::load(r(10), U32))),
                store(r(10), U32, r(11)),
                store(addr(1, 64), U64, increment(r(4))),
                store(addr(1, 80), U32, Expr::binary(Sub, r(5), Const(1))),
                set(2, r(8)),
            ],
            control: Control::Branch {
                condition: Expr::binary(BinaryOp::Eq, r(11), Const(0)),
                target: 2,
            },
        },
        IrInstruction {
            address: 1,
            size: 1,
            assignments: vec![],
            control: Control::Return(r(9)),
        },
        IrInstruction {
            address: 2,
            size: 1,
            assignments: vec![
                set(12, Expr::load(addr(1, 92), U32)),
                store(addr(1, 92), U32, increment(r(12))),
            ],
            control: Control::Return(r(9)),
        },
    ]
}
fn infer(code: Vec<IrInstruction>) -> Option<Names> {
    recover(&Program::new(0, 13, code).unwrap(), &[Reg(0)], None)
}

#[test]
fn recognizes_only_evidenced_values_and_agreeing_groups() {
    let names = infer(fixture()).unwrap();
    for (i, name) in [
        "bit_state",
        "input_stream",
        "buffered_bits",
        "bit_buffer",
        "input_cursor",
        "input_remaining",
        "input_byte",
        "buffered_bits",
        "buffered_bits",
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(names.get(Reg(i)), Some(name));
    }
    assert_eq!(names.get(Reg(9)), None);
    assert_eq!(names.get(Reg(10)), Some("consumed_low_addr"));
    assert_eq!(names.get(Reg(11)), Some("consumed_low"));
    assert_eq!(names.get(Reg(12)), Some("consumed_high"));
    assert_eq!(names.common(&[Reg(7), Reg(8)]), Some("buffered_bits"));
    assert_eq!(names.common(&[Reg(7), Reg(9)]), None);
    assert_eq!(names.common(&[Reg(7), Reg(5)]), None);
}

#[test]
fn rejects_near_misses_conflicts_and_overlapping_fields() {
    for (index, change) in [
        (0, set(1, Expr::load(addr(0, 8), U64))),
        (2, set(3, Expr::load(addr(0, 28), U32))),
        (5, set(6, Expr::load(r(4), Width::U16))),
        (6, set(7, Expr::binary(Add, r(2), Const(7)))),
        (
            10,
            store(
                addr(0, 24),
                U32,
                Expr::binary(Or, Expr::binary(Shl, r(3), Const(7)), r(6)),
            ),
        ),
        (14, store(addr(1, 64), U64, increment(r(0)))),
        (
            15,
            store(addr(1, 80), U32, Expr::binary(Sub, r(3), Const(1))),
        ),
        (16, set(2, r(9))),
    ] {
        let mut code = fixture();
        code[0].assignments[index] = change;
        assert!(infer(code).is_none(), "mutation {index}");
    }
    let mut code = fixture();
    code[0].assignments[4] = set(5, Expr::load(addr(1, 71), U32));
    code[0].assignments[15] = store(addr(1, 71), U32, Expr::binary(Sub, r(5), Const(1)));
    assert!(infer(code).is_none());
}

#[test]
fn requires_an_actual_carry_into_the_adjacent_word() {
    for i in 0..3 {
        let mut code = fixture();
        match i {
            0 => {
                code[0].control = Control::Branch {
                    condition: Expr::binary(BinaryOp::Ne, r(11), Const(0)),
                    target: 2,
                }
            }
            1 => {
                code[0].control = Control::Branch {
                    condition: Expr::binary(BinaryOp::Eq, r(8), Const(0)),
                    target: 2,
                }
            }
            _ => {
                code[2].assignments = vec![
                    set(12, Expr::load(addr(1, 96), U32)),
                    store(addr(1, 96), U32, increment(r(12))),
                ]
            }
        }
        let names = infer(code).unwrap();
        assert_eq!(names.get(Reg(11)), None);
        assert_eq!(names.get(Reg(12)), None);
        assert_eq!(names.get(Reg(6)), Some("input_byte"));
    }
}

fn adjacent() -> Vec<IrInstruction> {
    use crate::model::ir::renaming::{self, Unmapped};
    let mut code = fixture();
    let original = Program::new(0, 13, code.clone()).unwrap();
    let names = (1..13).map(|i| (i, Reg(i + 12))).collect();
    let renamed = renaming::relabel(&original, 25, &names, Unmapped::Identity).unwrap();
    for i in &mut code[1..] {
        i.control = Control::Jump(3)
    }
    for mut i in renamed.instructions().iter().cloned() {
        i.address += 3;
        if let Control::Branch { target, .. } = &mut i.control {
            *target += 3
        }
        code.push(i);
    }
    code
}

#[test]
fn reloaded_streams_must_agree_and_counts_may_flow_between_sites() {
    let scan = |code| recover(&Program::new(0, 25, code).unwrap(), &[Reg(0)], None);
    let mut code = adjacent();
    let names = scan(code.clone()).unwrap();
    for (reg, name) in [
        (1, "input_stream"),
        (2, "buffered_bits"),
        (4, "input_cursor"),
        (6, "input_byte"),
        (11, "consumed_low"),
    ] {
        assert_eq!(names.common(&[Reg(reg), Reg(reg + 12)]), Some(name));
    }
    // The second loop starts with the count produced by the first.
    code[3].assignments[1] = set(14, r(8));
    let names = scan(code.clone()).unwrap();
    assert_eq!(
        names.common(&[Reg(2), Reg(14), Reg(19)]),
        Some("buffered_bits")
    );
    code[3].assignments[1] = set(14, r(9));
    let names = scan(code.clone()).unwrap();
    assert_eq!(names.get(Reg(14)), None);
    assert_eq!(names.get(Reg(19)), None);
    // Unanchored cycles cannot provide the missing origin.
    code[3].assignments[1] = set(14, r(19));
    assert_eq!(scan(code).unwrap().get(Reg(14)), None);
    let mut code = adjacent();
    code[3].assignments[0] = set(13, Expr::load(addr(0, 56), U64));
    assert!(scan(code).is_none());
}

#[test]
fn input_copies_through_loops_need_a_unique_immutable_origin() {
    let scan = |mut defs: Vec<Assignment>| {
        let mut code = fixture();
        code[0].assignments[0] = set(1, Expr::load(addr(14, 48), U64));
        defs.append(&mut code[0].assignments);
        code[0].assignments = defs;
        recover(
            &Program::new(0, 18, code).unwrap(),
            &[Reg(14), Reg(15)],
            None,
        )
    };
    // The stream pointer comes directly from the parameter. The packed
    // state is accessed through a loop carrying an alias of that parameter.
    let chain = vec![set(0, r(14)), set(13, r(0)), set(0, r(13))];
    let names = scan(chain.clone()).unwrap();
    assert_eq!(names.get(Reg(14)), Some("bit_state"));
    assert_eq!(names.common(&[Reg(0), Reg(13)]), Some("state_base"));
    for value in [r(15), r(16), addr(14, 8), r(17)] {
        let mut defs = chain.clone();
        defs.extend([set(16, r(16)), set(0, value)]);
        assert!(scan(defs).is_none());
    }
    assert!(scan(vec![set(0, r(13)), set(13, r(0))]).is_none());
    assert!(scan(vec![set(0, r(14)), set(14, r(15))]).is_none());
}

fn switch_fixture(stride: u64, base: u64, case: u64) -> Vec<IrInstruction> {
    use BinaryOp::{Eq, Mul, Ult};
    let step = |address, assignments, control| IrInstruction {
        address,
        size: 1,
        assignments,
        control,
    };
    let offset = Expr::binary(Mul, r(2), Const(stride));
    let load = Expr::load(Expr::binary(Add, Const(600), offset), U32);
    let target = Expr::binary(
        Add,
        Expr::unary(UnaryOp::SignExtend(U32), load),
        Const(base),
    );
    let tag = |n| vec![store(addr(0, 28), U32, Const(n))];
    vec![
        step(
            0,
            vec![
                set(1, Expr::load(addr(0, 28), U32)),
                set(2, Expr::binary(Sub, r(1), Const(21))),
            ],
            Control::Branch {
                condition: Expr::binary(Ult, Const(2), r(2)),
                target: 3,
            },
        ),
        step(1, vec![set(3, target)], Control::Jump(2)),
        step(
            2,
            vec![],
            Control::Branch {
                condition: Expr::binary(Eq, r(3), Const(case)),
                target: 4,
            },
        ),
        step(3, vec![], Control::Return(r(3))),
        step(4, tag(21), Control::Jump(5)),
        step(5, tag(22), Control::Jump(6)),
        step(6, tag(23), Control::Return(Const(1))),
    ]
}

#[test]
fn state_names_need_related_bounds_pc_guard_and_writes() {
    let scan = |code| {
        let p = Program::new(0, 4, code).unwrap();
        let defs = Defs::collect(&p, &[Reg(0)]).unwrap();
        let mut names = Names::default();
        dispatch::recover(&p, &defs, Reg(0), &mut names, None)?;
        Some((p, names))
    };
    let good = || switch_fixture(4, 600, 4);
    let (p, n) = scan(good()).unwrap();
    for (id, name) in [(1, "state"), (2, "state_index"), (3, "target_pc")] {
        assert_eq!(n.get(Reg(id)), Some(name));
    }
    for pc in 4..=6 {
        assert_eq!(
            n.labels.name(p.cfg().block_at(pc).unwrap()),
            format!("state_{}", pc + 17)
        );
    }
    for code in [
        switch_fixture(2, 600, 4),
        switch_fixture(4, 601, 4),
        switch_fixture(4, 600, 5),
    ] {
        assert!(scan(code).is_none());
    }
    for i in 0..5 {
        let mut code = good();
        match i {
            0 => code[6].assignments.clear(),
            1 => code[6].assignments[0] = store(addr(0, 32), U32, Const(23)),
            2 => code[0].assignments[1] = set(2, Expr::binary(Sub, r(1), Const(u64::MAX))),
            3 => {
                code[0].control = Control::Branch {
                    condition: Expr::binary(BinaryOp::Ult, Const(2), r(1)),
                    target: 3,
                }
            }
            _ => {
                let assign = code[1].assignments.pop().unwrap();
                code[0].assignments.push(assign);
            }
        }
        assert!(scan(code).is_none(), "mutation {i}");
    }
}

#[test]
fn notes_link_only_complete_initial_tables_to_the_corresponding_selector() {
    let p = Program::new(0, 4, switch_fixture(4, 600, 4)).unwrap();
    let defs = Defs::collect(&p, &[Reg(0)]).unwrap();
    let notes = |branch, base, targets| {
        let image = InitialTable {
            branch,
            base,
            targets,
        };
        let mut names = Names::default();
        dispatch::recover(&p, &defs, Reg(0), &mut names, Some(&image)).unwrap();
        names.labels
    };
    let labels = notes(1, 600, vec![4, 5, 6]);
    assert_eq!(labels.note(Reg(3), 5), " /* initial state 22, slot 1 */");
    assert!(labels.note(Reg(1), 5).is_empty());
    assert!(labels.note(Reg(3), 7).is_empty());
    for wrong in [
        notes(2, 600, vec![4, 5, 6]),
        notes(1, 599, vec![4, 5, 6]),
        notes(1, 600, vec![4, 5]),
        notes(1, 600, vec![4, 4, 4]),
    ] {
        assert!(wrong.note(Reg(3), 4).is_empty());
    }
}

#[test]
fn only_name_a_dynamic_width_when_guard_subtraction_and_mask_agree() {
    use BinaryOp::{And, Eq, Ne, Shr, Xor};
    let trunc = |x| {
        Expr::unary(
            UnaryOp::Extract {
                start: 0,
                width: U32,
            },
            x,
        )
    };
    let pair = Expr::binary;
    let guard = |x: Expr, y: Expr| {
        let result = trunc(pair(Sub, x.clone(), y.clone()));
        let sign = pair(Shr, result.clone(), Const(31));
        let eq = pair(Eq, x.clone(), y.clone());
        let bits = pair(And, pair(Xor, x.clone(), y), pair(Xor, x, result));
        let overflow = pair(Ne, pair(And, bits, Const(1 << 31)), Const(0));
        pair(Xor, pair(Or, eq, pair(Xor, sign, overflow)), Const(1))
    };
    let offset = |r| pair(And, r, Const(31));
    let slice = |w, b| {
        pair(
            And,
            trunc(pair(Sub, trunc(pair(Shl, Const(1), offset(w))), Const(1))),
            pair(Shr, b, offset(r(5))),
        )
    };
    let fixture = || {
        vec![
            IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![set(1, Expr::load(addr(0, 80), U32)), set(2, r(1))],
                control: Control::Branch {
                    condition: guard(r(2), r(3)),
                    target: 2,
                },
            },
            IrInstruction {
                address: 1,
                size: 1,
                assignments: vec![
                    set(5, trunc(pair(Sub, r(3), r(2)))),
                    set(6, slice(r(2), r(4))),
                ],
                control: Control::Return(r(6)),
            },
            IrInstruction {
                address: 2,
                size: 1,
                assignments: vec![],
                control: Control::Return(Const(0)),
            },
        ]
    };
    let infer = |code| {
        let program = Program::new(0, 7, code).unwrap();
        let params = [Reg(0), Reg(3), Reg(4)];
        let defs = Defs::collect(&program, &params).unwrap();
        let mut names = Names::default();
        names
            .roles
            .extend([(3, "buffered_bits"), (4, "bit_buffer")]);
        width::recover(&program, &defs, &params, &mut names)?;
        Some(names)
    };
    let names = infer(fixture()).unwrap();
    assert_eq!(names.common(&[Reg(1), Reg(2)]), Some("bit_width"));
    assert_eq!(names.get(Reg(5)), Some("bit_offset"));
    for i in 0..7 {
        let mut bad = fixture();
        match i {
            0 => {
                bad[0].control = Control::Branch {
                    condition: guard(r(1), r(3)),
                    target: 2,
                }
            }
            1 => bad[1].assignments[0] = set(5, trunc(pair(Sub, r(3), r(1)))),
            2 => bad[1].assignments[1] = set(6, slice(r(1), r(4))),
            3 => bad[1].assignments[1] = set(6, slice(r(2), r(1))),
            4 => bad[1].assignments.insert(1, set(2, Const(3))),
            5 => bad[0].assignments[1] = set(2, r(0)),
            _ => {
                bad[0].control = Control::Branch {
                    condition: guard(r(3), r(2)),
                    target: 2,
                }
            }
        }
        assert!(infer(bad).is_none(), "mutation {i}");
    }
}
