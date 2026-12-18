//! Pure expressions observed only through a 32-bit destination. Do not
//! apply these rewrites at a full-width comparison, a shift input or an
//! address. Narrowing a result there could change a later instruction.
use super::*;
use BinaryOp::{Add, Mul, Or, Shl, Sub};
use Expr::{Binary, Const, Register};
use Width::{U8, U16, U32, U64};

fn unsigned(p: &Printer<'_>, r: Reg) -> Option<Width> {
    if p.signed_widths.contains_key(&r.0) || p.address_types.contains_key(&r.0) {
        return None;
    }
    p.widths.get(&r.0).copied()
}

// A shift by a positive constant below 32 has the same low word with
// or without a mask on its result. Widen *before* shifting, including
// a byte or half-word that would otherwise be promoted to signed int.
fn pack(p: &Printer<'_>, high: &Expr, low: &Expr) -> Option<String> {
    let (r, n) = match bit_slice::low_word(high) {
        Binary(Shl, r, n) if let Const(n @ 1..=31) = **n => (r, n),
        Binary(Mul, r, n) if **n == Const(2) => (r, 1),
        _ => return None,
    };
    let Register(r) = **r else { return None };
    let high = match unsigned(p, r)? {
        U64 => p.register(r),
        U8 | U16 | U32 => format!("(uint64_t){}", p.register(r)),
    };
    let low = if let Register(r) = *low {
        unsigned(p, r)?;
        p.register(r)
    } else {
        let slice = bit_slice::Slice::recognize(low)?;
        if slice.mask != bit_slice::Mask::Low(255) {
            return None;
        }
        slice.render(p)?.text
    };
    Some(format!("({high} << {n}) | {low}"))
}

pub(super) fn render(p: &Printer<'_>, value: &Expr, width: Width) -> Option<String> {
    if !p.region || width != U32 {
        return None;
    }
    let Binary(op, x, y) = value else { return None };
    if *op == Or {
        return pack(p, x, y).or_else(|| pack(p, y, x));
    }
    let Register(left) = **x else { return None };
    if unsigned(p, left)? != U32 {
        return None;
    }
    // Subtracting two words fits any wider signed promotion. Otherwise
    // unsigned arithmetic and the final destination both wrap at 32 bits.
    let right = match (*op, &**y) {
        (Sub, Const(k @ 0..=4096)) => k.to_string(),
        (Sub, Register(r)) if unsigned(p, *r)? <= U32 => p.register(*r),
        (Add, Const(k)) => {
            let delta = (*k as u32).wrapping_neg();
            if !(1..=4096).contains(&delta) {
                return None;
            }
            delta.to_string()
        }
        _ => return None,
    };
    Some(format!("{} - {right}", p.register(left)))
}
