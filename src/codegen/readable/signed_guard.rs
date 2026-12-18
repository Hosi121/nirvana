//! Recover a signed relation from the exact low-word operands of a
//! subtraction or a zero test. Raw high bits are irrelevant inside a
//! truncated subtraction but can change equality and the final shift.
use super::*;
use crate::model::ir::UnaryOp;
use BinaryOp::{And, Eq, Ne, Or, Shr, Sub, Xor};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Operand {
    Register(Reg),
    Immediate(i64),
    Scaled { reg: Reg, scale: u32, bias: u32 },
}

#[derive(Debug, PartialEq)]
struct Comparison {
    register: Reg,
    width: Width,
    right: Operand,
    operator: &'static str,
}

pub(super) fn render(printer: &Printer<'_>, condition: &Expr, invert: bool) -> Option<String> {
    let cmp = recover(condition, invert, |reg, width| {
        printer.widths.get(&reg.0).is_some_and(|w| *w <= width)
            && !printer.address_types.contains_key(&reg.0)
            && !printer.signed_widths.contains_key(&reg.0)
    })?;
    let signed = |reg| {
        format!(
            "nirvana_signed{}({})",
            cmp.width.bits(),
            printer.register(reg)
        )
    };
    let right = match cmp.right {
        Operand::Immediate(k) => k.to_string(),
        Operand::Register(reg) => signed(reg),
        Operand::Scaled { reg, scale, bias } => format!(
            "nirvana_signed32((uint64_t){} * {scale} + {bias})",
            printer.register(reg)
        ),
    };
    Some(format!("{} {} {right}", signed(cmp.register), cmp.operator))
}

/// Compare x against the low word of y * scale + bias. The subtraction
/// discards any high bits. Equality instead sees the entire sum, so it
/// needs a truncation or proof that the bias cannot carry out of bit 31.
fn scaled(expr: &Expr, width: Width, truncated: bool) -> Option<Operand> {
    if width != Width::U32 {
        return None;
    }
    let whole = low(expr, width);
    let (product, Expr::Const(bias)) = pair(whole.unwrap_or(expr), BinaryOp::Add)? else {
        return None;
    };
    let bias = u32::try_from(*bias).ok()?;
    let narrowed = low(product, width);
    let (Expr::Register(reg), Expr::Const(scale)) =
        pair(narrowed.unwrap_or(product), BinaryOp::Mul)?
    else {
        return None;
    };
    let scale = u32::try_from(*scale).ok()?;
    if scale == 0 {
        return None;
    }
    if !truncated && whole.is_none() {
        // All low products are multiples of g = gcd(scale, 2^32).
        // Their largest possible value is 2^32 - g.
        if narrowed.is_none() || bias >= 1u32 << scale.trailing_zeros() {
            return None;
        }
    }
    Some(Operand::Scaled {
        reg: *reg,
        scale,
        bias,
    })
}

fn pair(expr: &Expr, kind: BinaryOp) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Binary(op, a, b) if *op == kind => Some((a, b)),
        _ => None,
    }
}

fn low(expr: &Expr, width: Width) -> Option<&Expr> {
    match expr {
        Expr::Unary(UnaryOp::Extract { start: 0, width: w }, value) if *w == width => Some(value),
        Expr::Binary(And, value, mask) if **mask == Expr::Const(width.mask()) => Some(value),
        _ => None,
    }
}

fn word(expr: &Expr, width: Width, fits: impl Fn(Reg, Width) -> bool) -> Option<Operand> {
    match expr {
        Expr::Const(n) if *n <= width.mask() => {
            let k = UnaryOp::SignExtend(width).evaluate(*n) as i64;
            let sign = 1i64 << (width.bits() - 1);
            // Avoid tautological type-limit comparisons in warning-clean C.
            (k != -sign && k != sign - 1).then_some(Operand::Immediate(k))
        }
        Expr::Register(reg) if fits(*reg, width) => Some(Operand::Register(*reg)),
        _ => match low(expr, width)? {
            Expr::Register(reg) => Some(Operand::Register(*reg)),
            _ => None,
        },
    }
}

fn sign_bit(expr: &Expr) -> Option<(&Expr, Width)> {
    let (x, shift) = pair(expr, Shr)?;
    let width = match shift {
        Expr::Const(7) => Width::U8,
        Expr::Const(15) => Width::U16,
        Expr::Const(31) => Width::U32,
        _ => return None,
    };
    Some((x, width))
}

fn recover(
    mut expr: &Expr,
    mut invert: bool,
    fits: impl Fn(Reg, Width) -> bool,
) -> Option<Comparison> {
    // A branch layout may wrap a Boolean again to form a loop header.
    // Accept only when the inner idiom below yields exactly zero or one.
    for _ in 0..4 {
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

    let zero_literal = Expr::Const(0);
    let (left, right, width) = if let Some((value, width)) = sign_bit(less) {
        (value, &zero_literal, width)
    } else {
        let (sf, of) = pair(less, Xor)?;
        let (result, width) = sign_bit(sf)?;
        let (a, b) = pair(low(result, width)?, Sub)?;
        // OF for subtraction is the sign bit of (x ^ y) & (x ^ result).
        // Require the exact same masked result, and identical low-word
        // operands even when the subtraction elides a redundant truncation.
        let (masked, z) = pair(of, Ne)?;
        let (bits, mask) = pair(masked, And)?;
        let (signs, changed) = pair(bits, And)?;
        let (x, y) = pair(signs, Xor)?;
        let raw = |r| word(r, width, |_, _| true).or_else(|| scaled(r, width, true));
        if *z != Expr::Const(0)
            || *mask != Expr::Const(1 << (width.bits() - 1))
            || pair(changed, Xor)? != (x, result)
            || raw(a)? != raw(x)?
            || raw(b)? != raw(y)?
        {
            return None;
        }
        (x, y, width)
    };
    // Equality reads the full words. A bare register therefore needs the
    // final unsigned storage bound; a low slice establishes its own bound.
    let Operand::Register(register) = word(left, width, &fits)? else {
        return None;
    };
    let rhs = word(right, width, &fits).or_else(|| scaled(right, width, false))?;
    if rhs == Operand::Register(register)
        || zero.is_some_and(|eq| pair(eq, Eq) != Some((left, right)))
    {
        return None;
    }
    Some(Comparison {
        register,
        width,
        right: rhs,
        operator: match (zero.is_some(), invert) {
            (false, false) => "<",
            (false, true) => ">=",
            (true, false) => "<=",
            (true, true) => ">",
        },
    })
}

// Candidates for naming the width of a bit extraction. Report the
// operands of the comparison motif only. Actual rendering independently
// checks high bits against the chosen storage before removing any mask.
pub(super) fn word_bound(condition: &Expr) -> Option<(Reg, Reg, bool)> {
    let Comparison {
        register,
        width: Width::U32,
        right: Operand::Register(count),
        operator,
    } = recover(condition, false, |_, _| true)?
    else {
        return None;
    };
    match operator {
        ">" => Some((register, count, false)),
        "<=" => Some((register, count, true)),
        "<" => Some((count, register, false)),
        ">=" => Some((count, register, true)),
        _ => None,
    }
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
                            let Operand::Immediate(immediate) = cmp.right else {
                                panic!("expected an immediate")
                            };
                            assert_eq!(immediate, as_signed(k));
                            for &n in &inputs {
                                machine.registers[0] = n;
                                let x = as_signed(n);
                                let result = match cmp.operator {
                                    "<" => x < immediate,
                                    "<=" => x <= immediate,
                                    ">" => x > immediate,
                                    ">=" => x >= immediate,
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
    #[test]
    fn truncated_registers_match_signed_comparisons_even_with_unrelated_high_halves() {
        let w = Width::U32;
        let low = |x| Expr::unary(UnaryOp::Extract { start: 0, width: w }, x);
        let x = Register(Reg(0));
        let y = Register(Reg(1));
        let difference = low(binary(Sub, x.clone(), y.clone()));
        let sign = binary(Shr, difference.clone(), Const(31));
        let changed = binary(Xor, low(x.clone()), difference.clone());
        let signs = binary(Xor, low(x.clone()), low(y.clone()));
        let overflow = binary(
            Ne,
            binary(And, binary(And, signs, changed), Const(1 << 31)),
            Const(0),
        );
        let less = binary(Xor, sign, overflow);
        let equal = binary(Eq, low(x.clone()), low(y.clone()));
        let expr = binary(Or, equal.clone(), less.clone());
        let shape = recover(&expr, false, |_, _| false).unwrap();
        assert_eq!(
            shape,
            Comparison {
                register: Reg(0),
                width: w,
                right: Operand::Register(Reg(1)),
                operator: "<="
            }
        );
        assert_eq!(recover(&expr, true, |_, _| false).unwrap().operator, ">");
        let mut m = Machine::new(2, &[0, 0], 0).unwrap();
        let edges = [0u64, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff];
        for a in edges {
            for b in edges {
                m.registers[0] = 0x11223344_00000000 | a;
                m.registers[1] = 0xaabbccdd_00000000 | b;
                assert_eq!(expr.evaluate(&m).unwrap() != 0, (a as i32) <= (b as i32));
                assert_eq!(less.evaluate(&m).unwrap() != 0, (a as i32) < (b as i32));
            }
        }
        // The low bits no longer suffice if either full word participates
        // in equality, or if a different register feeds the subtraction.
        let full_test = binary(Eq, x.clone(), y.clone());
        assert!(recover(&binary(Or, full_test, less.clone()), false, |_, _| false).is_none());
        let bad_diff = low(binary(Sub, x.clone(), Register(Reg(2))));
        let wrong = binary(
            Xor,
            binary(Shr, bad_diff, Const(31)),
            pair(&less, Xor).unwrap().1.clone(),
        );
        assert!(recover(&binary(Or, equal, wrong), false, |_, _| false).is_none());
    }

    #[test]
    fn scaled_bound_must_agree_at_every_use_and_cannot_carry_past_the_mask() {
        let width = Width::U32;
        let x = Register(Reg(0));
        let low = |v| binary(And, v, Const(width.mask()));
        let term = |scale, bias, mask| {
            let product = binary(BinaryOp::Mul, Register(Reg(1)), Const(scale));
            binary(
                BinaryOp::Add,
                if mask { low(product) } else { product },
                Const(bias),
            )
        };
        let compare = |raw, limit: Expr| {
            let diff = low(binary(Sub, x.clone(), raw));
            let sf = binary(Shr, diff.clone(), Const(31));
            let bits = binary(
                And,
                binary(Xor, x.clone(), limit.clone()),
                binary(Xor, x.clone(), diff),
            );
            let of = binary(Ne, binary(And, bits, Const(1 << 31)), Const(0));
            binary(Or, binary(Eq, x.clone(), limit), binary(Xor, sf, of))
        };
        let raw = term(100_000, 10, false);
        let limit = term(100_000, 10, true);
        let expr = compare(raw.clone(), limit.clone());
        let fits = |r, w| r == Reg(0) && w == width;
        let cmp = recover(&expr, false, fits).unwrap();
        assert_eq!(cmp.operator, "<=");
        assert_eq!(
            cmp.right,
            Operand::Scaled {
                reg: Reg(1),
                scale: 100_000,
                bias: 10
            }
        );
        let mut m = Machine::new(2, &[0, 0], 0).unwrap();
        for y in [0u64, 1, 21474, 21475, 42949, 42950, 1 << 32, u64::MAX] {
            let rhs = (y as u32).wrapping_mul(100_000).wrapping_add(10);
            for v in [
                0,
                1,
                1 << 31,
                u32::MAX,
                rhs.wrapping_sub(1),
                rhs,
                rhs.wrapping_add(1),
            ] {
                m.registers[0] = v.into();
                m.registers[1] = y;
                assert_eq!(expr.evaluate(&m).unwrap() != 0, (v as i32) <= (rhs as i32));
            }
        }
        for changed in [
            compare(raw.clone(), raw.clone()),
            compare(term(100_000, 11, false), limit.clone()),
            compare(term(100_032, 10, false), limit),
            compare(term(100_000, 32, false), term(100_000, 32, true)),
            compare(term(37, 1, false), term(37, 1, true)),
        ] {
            assert!(recover(&changed, false, fits).is_none());
        }
        for (scale, bias) in [(100_000, 31), (37, 0)] {
            let ok = compare(term(scale, bias, false), term(scale, bias, true));
            assert!(recover(&ok, false, fits).is_some());
        }
        let wrapped = term(37, 1, false);
        assert!(recover(&compare(wrapped.clone(), low(wrapped)), false, fits).is_some());
    }

    #[test]
    fn signed_zero_test_needs_a_bounded_shift_result() {
        let x = Register(Reg(0));
        let nonpositive = |x: Expr| {
            binary(
                Or,
                binary(Eq, x.clone(), Const(0)),
                binary(Shr, x, Const(31)),
            )
        };
        let raw = nonpositive(x.clone());
        assert!(recover(&raw, false, |_, _| false).is_none());
        let masked = nonpositive(binary(And, x.clone(), Const(u32::MAX.into())));
        let comparison = recover(&masked, false, |_, _| false).unwrap();
        assert_eq!(
            comparison,
            Comparison {
                register: Reg(0),
                width: Width::U32,
                right: Operand::Immediate(0),
                operator: "<="
            }
        );
        assert_eq!(recover(&raw, false, |_, _| true).unwrap(), comparison);
        assert!(recover(&nonpositive(Expr::load(x, Width::U32)), false, |_, _| true).is_none());
        let mut m = Machine::new(1, &[0], 0).unwrap();
        for v in [
            0u64,
            1,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_ffff,
            1 << 32,
            u64::MAX,
        ] {
            m.registers[0] = v;
            assert_eq!(masked.evaluate(&m).unwrap() != 0, (v as i32) <= 0);
        }
    }
}
