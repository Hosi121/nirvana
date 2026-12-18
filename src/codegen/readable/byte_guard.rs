//! Recover a contiguous (possibly wrapping) byte interval from a pure
//! single-local branch. Evaluate the IR for the entire storage domain.
use super::*;
use crate::model::ir::{Machine, UnaryOp};

pub(super) fn render(printer: &Printer<'_>, condition: &Expr, invert: bool) -> Option<String> {
    if let Some(text) = character(printer, condition, invert) {
        return Some(text);
    }
    let (reg, range) = recover(condition, invert, |reg| {
        printer.widths.get(&reg.0) == Some(&Width::U8)
            && !printer.signed_widths.contains_key(&reg.0)
    })?;
    let x = printer.register(reg);
    Some(match range {
        (0, hi) => format!("{x} <= {hi}"),
        (lo, 255) => format!("{x} >= {lo}"),
        (lo, hi) if lo == hi => format!("{x} == {lo}"),
        (lo, hi) if lo.is_ascii_digit() && hi.is_ascii_digit() && lo < hi => {
            format!("{x} >= '{}' && {x} <= '{}'", lo as char, hi as char)
        }
        (lo, hi)
            if lo.saturating_sub(hi) > 2
                && (hi + 1).is_ascii_digit()
                && (lo - 1).is_ascii_digit() =>
        {
            format!(
                "{x} < '{}' || {x} > '{}'",
                (hi + 1) as char,
                (lo - 1) as char
            )
        }
        (lo, hi) if lo < hi => format!("{x} >= {lo} && {x} <= {hi}"),
        (lo, hi) if lo - hi == 2 => format!("{x} != {}", hi + 1),
        (lo, hi) => format!("{x} <= {hi} || {x} >= {lo}"),
    })
}

// A low-byte comparison may also read a second local as a shift
// count. Both operands must have unsigned storage. The low five bits
// always form a valid shift on a 32-bit or wider unsigned value.
fn character(printer: &Printer<'_>, condition: &Expr, invert: bool) -> Option<String> {
    let Expr::Binary(op @ (BinaryOp::Eq | BinaryOp::Ne), left, right) = condition else {
        return None;
    };
    let Expr::Const(n) = **right else { return None };
    let ch = u8::try_from(n).ok()?;
    if !ch.is_ascii_alphanumeric() {
        return None;
    }
    let Expr::Unary(
        UnaryOp::Extract {
            start: 0,
            width: Width::U8,
        },
        value,
    ) = &**left
    else {
        return None;
    };
    let unsigned = |reg: Reg| {
        !printer.signed_widths.contains_key(&reg.0) && !printer.address_types.contains_key(&reg.0)
    };
    let byte = match &**value {
        Expr::Register(reg) if unsigned(*reg) => format!("(uint8_t){}", printer.register(*reg)),
        Expr::Binary(BinaryOp::Shr, word, count) => {
            let Expr::Binary(BinaryOp::And, shift, mask) = &**count else {
                return None;
            };
            let (Expr::Register(x), Expr::Register(y), Expr::Const(31)) =
                (&**word, &**shift, &**mask)
            else {
                return None;
            };
            if !unsigned(*x)
                || !unsigned(*y)
                || !matches!(printer.widths.get(&x.0), Some(Width::U32 | Width::U64))
            {
                return None;
            }
            format!(
                "(uint8_t)({} >> ({} & 31))",
                printer.register(*x),
                printer.register(*y)
            )
        }
        _ => return None,
    };
    let symbol = if (*op == BinaryOp::Eq) ^ invert {
        "=="
    } else {
        "!="
    };
    Some(format!("{byte} {symbol} '{}'", ch as char))
}

fn recover(
    condition: &Expr,
    invert: bool,
    is_byte: impl Fn(Reg) -> bool,
) -> Option<(Reg, (u8, u8))> {
    let mut input = None;
    let mut work = vec![condition];
    let mut nodes = 0;
    while let Some(expr) = work.pop() {
        nodes += 1;
        if nodes > 96 {
            return None;
        }
        match expr {
            Expr::Register(r) if *input.get_or_insert(*r) != *r => return None,
            Expr::Load { .. } | Expr::CheckMemory { .. } => return None,
            _ => work.extend(expr.children().into_iter().flatten()),
        }
    }
    let reg = input?;
    // A comparison against a truncated (byte + bias) is six nodes.
    if nodes < 6 || reg.0 >= 4096 || !is_byte(reg) {
        return None;
    }
    let mut machine = Machine::new(reg.0 + 1, &vec![0; reg.0 + 1], 0).ok()?;
    let mut values = [false; 256];
    for x in 0..=u8::MAX {
        machine.registers[reg.0] = u64::from(x);
        values[x as usize] = (condition.evaluate(&machine).ok()? != 0) ^ invert;
    }
    // A circular interval has exactly one rising and one falling edge.
    // Reject constant predicates too, keeping all original operand uses.
    let mut lo = None;
    let mut hi = None;
    for x in 0..=u8::MAX {
        let prev = x.wrapping_sub(1);
        match (values[prev as usize], values[x as usize]) {
            (false, true) if lo.replace(x).is_some() => return None,
            (true, false) => hi = Some(prev),
            _ => {}
        }
    }
    Some((reg, (lo?, hi?)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digit_range_after_a_wrapping_addition_in_a_wider_word() {
        let guard = Expr::binary(
            BinaryOp::Ult,
            Expr::Const(8),
            Expr::unary(
                UnaryOp::Extract {
                    start: 0,
                    width: Width::U32,
                },
                Expr::binary(
                    BinaryOp::Add,
                    Expr::Register(Reg(0)),
                    Expr::Const(0xffff_ffcf),
                ),
            ),
        );
        assert_eq!(recover(&guard, false, |_| true), Some((Reg(0), (58, 48))));
        assert_eq!(recover(&guard, true, |_| true), Some((Reg(0), (49, 57))));
        assert!(recover(&guard, true, |_| false).is_none());
    }

    #[test]
    fn wrapping_byte_ranges_preserve_both_branch_polarities() {
        let x = Expr::Register(Reg(1));
        let masked = |value| Expr::binary(BinaryOp::And, value, Expr::Const(255));
        let guard = |value| {
            Expr::binary(
                BinaryOp::Ule,
                masked(Expr::binary(BinaryOp::Sub, x.clone(), value)),
                Expr::Const(67),
            )
        };
        let condition = guard(Expr::Const(60));
        for invert in [false, true] {
            let (_, (lo, hi)) = recover(&condition, invert, |_| true).unwrap();
            for n in 0..=u8::MAX {
                let matches = if lo <= hi {
                    (lo..=hi).contains(&n)
                } else {
                    n <= hi || n >= lo
                };
                assert_eq!(matches, (60..=127).contains(&n) ^ invert);
            }
        }
        assert!(recover(&condition, false, |_| false).is_none());
        for value in [
            Expr::Register(Reg(2)),
            Expr::load(x.clone(), Width::U8),
            Expr::binary(BinaryOp::Mul, x.clone(), Expr::Const(3)),
        ] {
            assert!(recover(&guard(value), false, |_| true).is_none());
        }
    }
}
