//! Recover only the exact register/immediate CMP and self-TEST sequences
//! emitted by this lifter. Module IR can also come from other producers.
use super::*;
use crate::model::ir::UnaryOp;

pub(crate) struct Comparison {
    pub register: Reg,
    pub width: Width,
    pub immediate: u64,
    pub test: bool,
    pub signed: bool,
    pub operator: &'static str,
}

pub(crate) fn comparison(
    producer: &IrInstruction,
    branch: &IrInstruction,
    invert: bool,
) -> Option<Comparison> {
    let Control::Branch {
        condition: guard, ..
    } = &branch.control
    else {
        return None;
    };
    if producer.control != Control::Next
        || !branch.assignments.is_empty()
        || producer.address.checked_add(u64::from(producer.size))? != branch.address
    {
        return None;
    }
    let [left, right, ..] = producer.assignments.as_slice() else {
        return None;
    };
    if left.destination != Place::Register(Reg(A)) || right.destination != Place::Register(Reg(V)) {
        return None;
    }
    let (register, width) = match &left.value {
        Expr::Register(reg) => (*reg, Width::U64),
        Expr::Unary(UnaryOp::Extract { start: 0, width }, item) => {
            let Expr::Register(reg) = **item else {
                return None;
            };
            (reg, *width)
        }
        _ => return None,
    };
    if register.0 >= CF {
        return None;
    }
    let (kind, immediate) = match right.value {
        Expr::Const(n) if n <= width.mask() => (Alu::Cmp, n),
        _ if right.value == left.value => (Alu::Test, 0),
        _ => return None,
    };
    let test = kind == Alu::Test;
    let cc = (2..=7).chain(12..=15).find(|&cc| condition(cc) == *guard)? ^ u8::from(invert);
    let signed = cc >= 12;
    // Signed 64-bit conversion needs a separate portable C representation.
    // Skip constant range tests that would cause -Wtype-limits warnings.
    if (test && !matches!(cc, 4 | 5))
        || (signed && (width == Width::U64 || immediate >= width.mask() >> 1))
        || (matches!(cc, 2 | 3) && immediate == 0)
        || (matches!(cc, 6 | 7) && immediate == width.mask())
    {
        return None;
    }
    let mut expected = Lifter {
        next: branch.address,
        assignments: Vec::new(),
    };
    expected.alu_core(kind, width, left.value.clone(), right.value.clone(), false);
    if expected.assignments != producer.assignments {
        return None;
    }
    Some(Comparison {
        register,
        width,
        immediate,
        test,
        signed,
        operator: match cc {
            2 | 12 => "<",
            3 | 13 => ">=",
            4 => "==",
            5 => "!=",
            6 | 14 => "<=",
            7 | 15 => ">",
            _ => unreachable!(),
        },
    })
}
