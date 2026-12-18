//! Recover only the exact register CMP and self-TEST sequences
//! emitted by this lifter. Module IR can also come from other producers.
use super::*;
use crate::model::ir::UnaryOp;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ComparisonRhs {
    Immediate(u64),
    Register(Reg),
    SelfTest,
}

pub(crate) struct Comparison {
    pub register: Reg,
    pub width: Width,
    pub rhs: ComparisonRhs,
    pub signed: bool,
    pub operator: &'static str,
}

fn operand(value: &Expr) -> Option<(Reg, Width)> {
    let (register, width) = match value {
        Expr::Register(reg) => (*reg, Width::U64),
        Expr::Unary(UnaryOp::Extract { start: 0, width }, item) => {
            let Expr::Register(reg) = **item else {
                return None;
            };
            (reg, *width)
        }
        _ => return None,
    };
    (register.0 < CF).then_some((register, width))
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
    use ComparisonRhs::*;
    let (register, width) = operand(&left.value)?;
    let (kind, rhs) = match right.value {
        Expr::Const(n) if n <= width.mask() => (Alu::Cmp, Immediate(n)),
        _ if right.value == left.value => (Alu::Test, SelfTest),
        _ => {
            let (reg, bits) = operand(&right.value)?;
            if width != bits || reg == register {
                return None;
            }
            (Alu::Cmp, Register(reg))
        }
    };
    let cc = (2..=7).chain(12..=15).find(|&cc| condition(cc) == *guard)? ^ u8::from(invert);
    let signed = cc >= 12;
    // Signed 64-bit conversion needs a separate portable C representation.
    // Skip constant range tests that would cause -Wtype-limits warnings.
    // Self-TEST clears OF and leaves the sign and zero of the source.
    if (rhs == SelfTest && !signed && !matches!(cc, 4 | 5))
        || (signed && width == Width::U64)
        || matches!(rhs, Immediate(n) if
              signed && n >= width.mask() >> 1
              || matches!(cc, 2 | 3) && n == 0
              || matches!(cc, 6 | 7) && n == width.mask())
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
        rhs,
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
