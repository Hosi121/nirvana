//! Read narrow signed comparisons from the *rendered* operands. In this
//! grammar the flag expressions can only read one unsigned local and an
//! immediate. They cannot conceal another input, a load or a memory check.
use super::*;
use crate::model::ir::UnaryOp;
use BinaryOp::{And, Eq, Ne, Or, Shr, Sub, Xor};

#[derive(Debug, PartialEq)]
struct Comparison {
    register: Reg,
    width: Width,
    immediate: i64,
    operator: &'static str,
}

pub(super) fn render(printer: &Printer<'_>, condition: &Expr, invert: bool) -> Option<String> {
    let cmp = recover(condition, invert, |reg, width| {
        printer.widths.get(&reg.0).is_some_and(|w| *w <= width)
            && !printer.address_types.contains_key(&reg.0)
            && !printer.signed_widths.contains_key(&reg.0)
    })?;
    Some(format!(
        "nirvana_signed{}({}) {} {}",
        cmp.width.bits(),
        printer.register(cmp.register),
        cmp.operator,
        cmp.immediate
    ))
}

fn pair(expr: &Expr, kind: BinaryOp) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Binary(op, a, b) if *op == kind => Some((a, b)),
        _ => None,
    }
}

fn recover(
    mut expr: &Expr,
    mut invert: bool,
    fits: impl Fn(Reg, Width) -> bool,
) -> Option<Comparison> {
    // The exact flag idiom checked below produces only 0 or 1. These
    // wrappers can be introduced both by lifting and by branch layout.
    for _ in 0..2 {
        let Expr::Binary(op, inner, rhs) = expr else {
            break;
        };
        match (op, &**rhs) {
            (Eq, Expr::Const(0)) | (Xor, Expr::Const(1)) => invert = !invert,
            (Ne, Expr::Const(0)) => {}
            _ => break,
        }
        expr = inner;
    }
    let (zero, less) = match pair(expr, Or) {
        Some((zero, less)) => (Some(zero), less),
        None => (None, expr),
    };
    let (sf, of) = pair(less, Xor)?;
    let (result, shift) = pair(sf, Shr)?;
    let Expr::Unary(UnaryOp::Extract { start: 0, width }, diff) = result else {
        return None;
    };
    let (left, right) = pair(diff, Sub)?;
    let (Expr::Register(register), Expr::Const(k)) = (left, right) else {
        return None;
    };
    let bit = width.bits() - 1;
    if *width == Width::U64
        || *shift != Expr::Const(bit.into())
        || *k > width.mask()
        || !fits(*register, *width)
    {
        return None;
    }

    // OF for subtraction is the sign bit of (x ^ k) & (x ^ result).
    // Require the very same masked subtraction at both uses. In particular
    // do not infer equality from two different registers sharing a C name.
    let (masked, z) = pair(of, Ne)?;
    let (bits, mask) = pair(masked, And)?;
    let (signs, changed) = pair(bits, And)?;
    if *z != Expr::Const(0)
        || *mask != Expr::Const(1 << bit)
        || pair(signs, Xor)? != (left, right)
        || pair(changed, Xor)? != (left, result)
        || zero.is_some_and(|eq| pair(eq, Eq) != Some((left, right)))
    {
        return None;
    }
    let immediate = UnaryOp::SignExtend(*width).evaluate(*k) as i64;
    // Avoid tautological type-limit comparisons in warning-clean C.
    if immediate == -(1_i64 << bit) || immediate == (1_i64 << bit) - 1 {
        return None;
    }
    Some(Comparison {
        register: *register,
        width: *width,
        immediate,
        operator: match (zero.is_some(), invert) {
            (false, false) => "<",
            (false, true) => ">=",
            (true, false) => "<=",
            (true, true) => ">",
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::Machine;
    use Expr::{Const, Register};

    fn binary(op: BinaryOp, a: Expr, b: Expr) -> Expr {
        Expr::binary(op, a, b)
    }

    fn guard(width: Width, k: u64, eq: bool) -> Expr {
        let x = Register(Reg(0));
        let value = Expr::unary(
            UnaryOp::Extract { start: 0, width },
            binary(Sub, x.clone(), Const(k)),
        );
        let bit = width.bits() - 1;
        let sign = binary(Shr, value.clone(), Const(bit.into()));
        let signs = binary(Xor, x.clone(), Const(k));
        let change = binary(Xor, x.clone(), value);
        let overflow = binary(
            Ne,
            binary(And, binary(And, signs, change), Const(1 << bit)),
            Const(0),
        );
        let less = binary(Xor, sign, overflow);
        if eq {
            binary(Or, binary(Eq, x, Const(k)), less)
        } else {
            less
        }
    }

    #[test]
    fn signed_zero_overflow_and_shift_must_agree_with_the_final_storage() {
        let mut machine = Machine::new(1, &[0], 0).unwrap();
        for width in [Width::U8, Width::U16, Width::U32] {
            let sign = 1 << (width.bits() - 1);
            let mut inputs = vec![
                0,
                1,
                6,
                7,
                8,
                sign - 1,
                sign,
                sign + 1,
                width.mask() - 1,
                width.mask(),
            ];
            if width == Width::U8 {
                inputs = (0..=255).collect();
            }
            for k in [0, 1, 7, sign - 2, sign + 1, width.mask()] {
                for inclusive in [false, true] {
                    let raw = guard(width, k, inclusive);
                    for wrap in [None, Some((Eq, 0)), Some((Ne, 0)), Some((Xor, 1))] {
                        let expr = match wrap {
                            Some((op, n)) => binary(op, raw.clone(), Const(n)),
                            None => raw.clone(),
                        };
                        for invert in [false, true] {
                            let cmp =
                                recover(&expr, invert, |r, w| r == Reg(0) && w == width).unwrap();
                            assert_eq!(cmp.register, Reg(0));
                            assert_eq!(cmp.width, width);
                            let as_signed = |n: u64| {
                                if n >= sign {
                                    n as i64 - (sign as i64) * 2
                                } else {
                                    n as i64
                                }
                            };
                            assert_eq!(cmp.immediate, as_signed(k));
                            for &n in &inputs {
                                machine.registers[0] = n;
                                let x = as_signed(n);
                                let result = match cmp.operator {
                                    "<" => x < cmp.immediate,
                                    "<=" => x <= cmp.immediate,
                                    ">" => x > cmp.immediate,
                                    ">=" => x >= cmp.immediate,
                                    _ => unreachable!(),
                                };
                                assert_eq!(
                                    result,
                                    (expr.evaluate(&machine).unwrap() != 0) ^ invert
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn reject_changed_dependencies_failing_reads_and_inconsistent_widths() {
        let original = guard(Width::U32, 7, true);
        let reject = |expr: &Expr| assert!(recover(expr, false, |_, _| true).is_none());
        assert!(recover(&original, false, |_, _| false).is_none());
        reject(&guard(Width::U8, 256, true));
        reject(&guard(Width::U64, 7, true));
        reject(&binary(Xor, original.clone(), Const(2)));
        let (equal, less) = pair(&original, Or).unwrap();
        let (sign, overflow) = pair(less, Xor).unwrap();
        let (result, _) = pair(sign, Shr).unwrap();
        for other in [Register(Reg(1)), Expr::load(Register(Reg(0)), Width::U32)] {
            reject(&binary(Or, binary(Eq, other, Const(7)), less.clone()));
        }
        let another = guard(Width::U16, 7, false);
        let different = guard(Width::U32, 8, false);
        for changed in [
            binary(
                Xor,
                binary(Shr, result.clone(), Const(30)),
                overflow.clone(),
            ),
            binary(Xor, sign.clone(), pair(&another, Xor).unwrap().1.clone()),
            binary(Xor, sign.clone(), pair(&different, Xor).unwrap().1.clone()),
            binary(Xor, sign.clone(), Expr::load(Register(Reg(0)), Width::U8)),
            binary(Or, equal.clone(), different),
        ] {
            reject(&changed);
        }
    }
}
