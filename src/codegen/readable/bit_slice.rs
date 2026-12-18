//! Show a low slice of two unsigned locals. Count masks are part of the
//! machine operation, even for out-of-range shifts or a requested width of 32.
use super::*;
use crate::model::ir::UnaryOp;
use BinaryOp::{And, Shl, Shr, Sub};
use Expr::{Binary, Const, Register};

mod values;
pub(super) use values::annotate;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(super) enum Mask {
    All,
    Low(u32),
    Dynamic(Reg),
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(super) struct Slice {
    pub word: Reg,
    pub offset: Reg,
    pub mask: Mask,
}

fn count(expr: &Expr) -> Option<Reg> {
    let Binary(And, value, mask) = expr else {
        return None;
    };
    let (Register(r), Const(31)) = (&**value, &**mask) else {
        return None;
    };
    Some(*r)
}

pub(super) fn low_word(expr: &Expr) -> &Expr {
    match expr {
        Expr::Unary(
            UnaryOp::Extract {
                start: 0,
                width: Width::U32,
            },
            inner,
        ) => inner,
        Binary(And, inner, mask) if **mask == Const(u32::MAX.into()) => inner,
        _ => expr,
    }
}

fn mask(expr: &Expr) -> Option<Mask> {
    if let Const(n @ 1..=0xffff) = *expr
        && (n + 1).is_power_of_two()
    {
        return Some(Mask::Low(n as u32));
    }
    let Binary(Sub, shift, one) = low_word(expr) else {
        return None;
    };
    let Binary(Shl, bit, width) = low_word(shift) else {
        return None;
    };
    if **bit != Const(1) || **one != Const(1) {
        return None;
    }
    Some(Mask::Dynamic(count(width)?))
}

impl Slice {
    fn shifted(expr: &Expr, mask: Mask) -> Option<Self> {
        let Binary(Shr, word, shift) = expr else {
            return None;
        };
        let Register(word) = **word else { return None };
        Some(Self {
            word,
            offset: count(shift)?,
            mask,
        })
    }
    pub(super) fn recognize(expr: &Expr) -> Option<Self> {
        match expr {
            Binary(And, x, y) => [(&**x, &**y), (&**y, &**x)]
                .into_iter()
                .find_map(|(v, m)| Self::shifted(v, mask(m)?)),
            Expr::Unary(
                UnaryOp::Extract {
                    start: 0,
                    width: w @ (Width::U8 | Width::U16),
                },
                x,
            ) => Self::shifted(x, Mask::Low(w.mask() as u32)),
            _ => Self::shifted(expr, Mask::All),
        }
    }
    pub(super) fn render(self, p: &Printer<'_>) -> Option<Render> {
        let unsigned =
            |r: Reg| !p.signed_widths.contains_key(&r.0) && !p.address_types.contains_key(&r.0);
        let width = p.widths.get(&self.word.0).copied()?;
        if !unsigned(self.word)
            || !unsigned(self.offset)
            || !matches!(width, Width::U32 | Width::U64)
        {
            return None;
        }
        let value = format!(
            "{} >> ({} & 31)",
            p.register(self.word),
            p.register(self.offset)
        );
        let (text, precedence) = match self.mask {
            Mask::All => (value, 9),
            Mask::Low(255) => (format!("(uint8_t)({value})"), 13),
            Mask::Low(65535) => (format!("(uint16_t)({value})"), 13),
            Mask::Low(n) => (format!("({value}) & {n}"), 6),
            Mask::Dynamic(n) => {
                if !unsigned(n) {
                    return None;
                }
                // The shift count is at most 31. Even if the original
                // included word truncations, both results fit in a u32.
                (
                    format!(
                        "({value}) & ((UINT32_C(1) << ({} & 31)) - 1)",
                        p.register(n)
                    ),
                    6,
                )
            }
        };
        // Only an uncast 64-bit operand guarantees 64-bit arithmetic
        // to enclosing expressions. Otherwise leave promotion explicit.
        Some(Render {
            text,
            precedence,
            unsigned: width == Width::U64 && !matches!(self.mask, Mask::Low(255 | 65535)),
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::Machine;

    fn slice(width: Expr, shift: Expr, mask: u64) -> Expr {
        let word = |x| {
            Expr::unary(
                UnaryOp::Extract {
                    start: 0,
                    width: Width::U32,
                },
                x,
            )
        };
        let count = |x| Expr::binary(And, x, Const(mask));
        let low = word(Expr::binary(
            Sub,
            word(Expr::binary(Shl, Const(1), count(width))),
            Const(1),
        ));
        Expr::binary(And, low, Expr::binary(Shr, Register(Reg(0)), count(shift)))
    }

    #[test]
    fn recognize_word_mask_and_offset_only_with_matching_shift_counts() {
        let input = Register(Reg(2));
        let shift = Register(Reg(1));
        let expr = slice(input.clone(), shift.clone(), 31);
        let parsed = Slice::recognize(&expr).unwrap();
        assert_eq!(
            parsed,
            Slice {
                word: Reg(0),
                offset: Reg(1),
                mask: Mask::Dynamic(Reg(2))
            }
        );
        let mut m = Machine::new(3, &[0; 3], 0).unwrap();
        for x in [
            0u64,
            1,
            0x80000000,
            u32::MAX.into(),
            u64::MAX,
            0xadef9888_578c1236,
        ] {
            m.registers[0] = x;
            for offset in 0..64 {
                m.registers[1] = 0xaabc000000000000 | offset;
                for width in 0..64 {
                    m.registers[2] = 0xccbb000000000000 | width;
                    let expected = (x >> (offset & 31)) & ((1u64 << (width & 31)) - 1);
                    assert_eq!(expr.evaluate(&m).unwrap(), expected);
                }
            }
        }
        for bad in [
            slice(input.clone(), shift.clone(), 63),
            slice(Expr::load(input.clone(), Width::U32), shift.clone(), 31),
            slice(input.clone(), Expr::load(shift.clone(), Width::U32), 31),
            Expr::binary(Shr, input.clone(), shift.clone()),
            Expr::binary(Shr, input, Expr::binary(And, shift, Const(32))),
        ] {
            assert!(Slice::recognize(&bad).is_none());
        }
    }
}
