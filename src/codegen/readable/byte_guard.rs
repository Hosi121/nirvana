//! Recover a contiguous (possibly wrapping) byte interval from a pure
//! single-local branch. Evaluate the IR for the entire storage domain.
use super::*;
use crate::model::ir::Machine;

pub(super) fn render(printer: &Printer<'_>, condition: &Expr, invert: bool) -> Option<String> {
    let (reg, range) = recover(condition, invert, |reg| {
        printer.widths.get(&reg.0) == Some(&Width::U8)
            && !printer.signed_widths.contains_key(&reg.0)
    })?;
    let x = printer.register(reg);
    Some(match range {
        (0, hi) => format!("{x} <= {hi}"),
        (lo, 255) => format!("{x} >= {lo}"),
        (lo, hi) if lo == hi => format!("{x} == {lo}"),
        (lo, hi) if lo < hi => format!("{x} >= {lo} && {x} <= {hi}"),
        (lo, hi) if lo - hi == 2 => format!("{x} != {}", hi + 1),
        (lo, hi) => format!("{x} <= {hi} || {x} >= {lo}"),
    })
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
    if nodes < 7 || reg.0 >= 4096 || !is_byte(reg) {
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
