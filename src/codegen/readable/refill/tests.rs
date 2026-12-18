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
    recover(&Program::new(0, 13, code).unwrap(), &[Reg(0)])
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
