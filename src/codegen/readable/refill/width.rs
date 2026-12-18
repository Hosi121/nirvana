//! A variable count also serves as the width of a bit slice when the
//! successful refill test, subtraction and mask agree on the same locals.
use super::super::bit_slice::{Mask, Slice};
use super::*;

// Only call an initial load part of the width when every update of
// that register is a constant, a word reload or an increment.
fn members(defs: &Defs<'_>, width: Reg) -> Option<BTreeSet<usize>> {
    let mut result = BTreeSet::from([width.0]);
    for expr in defs.values.get(&width.0)? {
        match word(expr) {
            Expr::Const(0..=32) | Expr::Load { width: U32, .. } => {}
            Expr::Register(r) if matches!(defs.single(*r), Some(Expr::Load { width: U32, .. })) => {
                result.insert(r.0);
            }
            step if operation(step, Add, 1).and_then(reg) == Some(width) => {}
            _ => return None,
        }
    }
    Some(result)
}

pub(super) fn recover(
    program: &Program,
    defs: &Defs<'_>,
    params: &[Reg],
    names: &mut Names,
) -> Option<()> {
    let mut candidate = None;
    let mut offsets = BTreeSet::new();
    for i in program.instructions() {
        let Control::Branch { condition, target } = &i.control else {
            continue;
        };
        let Some((width, count, taken)) = signed_guard::word_bound(condition) else {
            continue;
        };
        if names.get(count) != Some("buffered_bits") || names.get(width).is_some() {
            continue;
        }
        let pc = if taken {
            *target
        } else {
            i.address.checked_add(u64::from(i.size))?
        };
        let block = program.cfg().block(program.cfg().block_at(pc)?);
        if block.predecessors.len() != 1 || block.instructions.len() > 32 {
            continue;
        }
        let mut delta = None;
        for a in program.instructions()[block.instructions.clone()]
            .iter()
            .flat_map(|ins| &ins.assignments)
            .take(128)
        {
            if let Some(slice) = Slice::recognize(&a.value)
                && slice.mask == Mask::Dynamic(width)
                && Some(slice.offset) == delta
                && names.get(slice.word) == Some("bit_buffer")
            {
                if candidate.replace(width).is_some_and(|r| r != width) {
                    return None;
                }
                offsets.insert(slice.offset.0);
            }
            let Place::Register(dest) = a.destination else {
                continue;
            };
            if dest == width || dest == count {
                break;
            }
            if let Expr::Binary(Sub, x, y) = word(&a.value)
                && reg(x) == Some(count)
                && reg(y) == Some(width)
                && defs.single(dest).is_some()
            {
                delta = Some(dest);
            }
        }
    }
    let ids = members(defs, candidate?)?;
    if ids
        .iter()
        .any(|&id| names.get(Reg(id)).is_some() || params.contains(&Reg(id)))
    {
        return None;
    }
    for id in ids {
        names.roles.insert(id, "bit_width");
    }
    for id in offsets {
        if !params.contains(&Reg(id)) {
            names.roles.entry(id).or_insert("bit_offset");
        }
    }
    Some(())
}
