//! Name state dispatch from the data read by the switch. Require a
//! checked table index derived from a state field, matching state stores,
//! and actual target guards. No immutable jump table or target assumed.
use super::*;
use crate::control_flow::cfg::BlockId;
use BinaryOp::{Eq, Mul, Ult};

struct Dispatch {
    state: Reg,
    slot: Reg,
    pc: Reg,
    selector: Reg,
    table: u64,
    branch: u64,
    field: Field,
    first: u64,
    last: u64,
}

// The guard tests the loaded PC and sends a mismatch to the next guard.
// Certify the connection to that same table element, including base and
// stride. This evidence only names variables; the switches are checked
// independently by the layout pass.
fn dispatch(
    program: &Program,
    defs: &Defs<'_>,
    state: Reg,
    i: &crate::model::ir::IrInstruction,
) -> Option<Dispatch> {
    let Control::Branch {
        condition: Expr::Binary(Ult, hi, index),
        target: bypass,
    } = &i.control
    else {
        return None;
    };
    let Expr::Const(bound @ 2..=255) = **hi else {
        return None;
    };
    let slot = defs.root(reg(index)?)?;
    let Expr::Binary(Sub, value, lo) = word(defs.single(slot)?) else {
        return None;
    };
    let Expr::Const(first) = **lo else {
        return None;
    };
    let last = first.checked_add(bound)?;
    if last > u64::from(u32::MAX) {
        return None;
    }
    let value = defs.root(reg(value)?)?;
    let field = defs.load(defs.single(value)?, U32)?;
    if field.base != state {
        return None;
    }
    let cfg = program.cfg();
    let end = |addr| -> Option<_> {
        let b = cfg.block(cfg.block_at(addr)?);
        program.instructions().get(b.instructions.end - 1)
    };
    let load_pc = i.address.checked_add(u64::from(i.size))?;
    let load_block = cfg.block(cfg.block_at(load_pc)?);
    if load_pc == *bypass || load_block.predecessors.len() != 1 {
        return None;
    }
    let Control::Jump(guard) = end(load_pc)?.control else {
        return None;
    };
    let Control::Branch {
        condition: Expr::Binary(Eq, actual, key),
        target,
    } = &end(guard)?.control
    else {
        return None;
    };
    if **key != Expr::Const(*target) {
        return None;
    }
    let pc = defs.root(reg(actual)?)?;
    if !program.instructions()[load_block.instructions.clone()]
        .iter()
        .flat_map(|step| &step.assignments)
        .any(|a| a.destination == Place::Register(pc))
    {
        return None;
    }
    let Expr::Binary(Add, offset, table) = defs.single(pc)? else {
        return None;
    };
    let Expr::Unary(UnaryOp::SignExtend(U32), element) = &**offset else {
        return None;
    };
    let Expr::Load {
        address,
        width: U32,
    } = &**element
    else {
        return None;
    };
    let Expr::Binary(Add, base, scaled) = &**address else {
        return None;
    };
    let Expr::Binary(Mul, subscript, stride) = &**scaled else {
        return None;
    };
    let Expr::Const(address) = **table else {
        return None;
    };
    if table != base || **stride != Expr::Const(4) || defs.root(reg(subscript)?)? != slot {
        return None;
    }
    Some(Dispatch {
        state: value,
        slot,
        pc,
        selector: reg(actual)?,
        branch: end(load_pc)?.address,
        table: address,
        field,
        first,
        last,
    })
}

pub(super) fn recover(
    program: &Program,
    defs: &Defs<'_>,
    base: Reg,
    names: &mut Names,
    initial: Option<&InitialTable>,
) -> Option<()> {
    let mut candidates = program
        .instructions()
        .iter()
        .filter_map(|i| dispatch(program, defs, base, i));
    let d = candidates.next()?;
    if candidates.next().is_some() {
        return None;
    }
    let mut tags = BTreeMap::<u64, Vec<BlockId>>::new();
    let mut loads = BTreeSet::new();
    let mut written = BTreeMap::<BlockId, BTreeSet<u64>>::new();
    for block in program.cfg().blocks() {
        for a in program.instructions()[block.instructions.clone()]
            .iter()
            .flat_map(|i| &i.assignments)
        {
            if let Expr::Load {
                address,
                width: U32,
            } = &a.value
                && let Some(field) = defs.field(address)
                && field.base == base
            {
                loads.insert(field.offset);
            }
            let Place::Memory {
                address,
                width: U32,
            } = &a.destination
            else {
                continue;
            };
            let Some(field) = defs.field(address) else {
                continue;
            };
            if field == d.field {
                if let Expr::Const(value) = a.value
                    && (d.first..=d.last).contains(&value)
                {
                    tags.entry(value).or_default().push(block.id);
                }
            } else if field.base == base && matches!(a.value, Expr::Register(_)) {
                written.entry(block.id).or_default().insert(field.offset);
            }
        }
    }
    if tags.len() as u64 != d.last - d.first + 1 {
        return None;
    }
    let mut roles = BTreeMap::new();
    for &id in defs.values.keys() {
        let Some(origin) = defs.root(Reg(id)) else {
            continue;
        };
        let name = if origin == d.state {
            "state"
        } else if origin == d.slot {
            "state_index"
        } else if origin == d.pc {
            "target_pc"
        } else {
            continue;
        };
        if names.roles.contains_key(&id) {
            return None;
        }
        roles.insert(id, name);
    }
    names.roles.extend(roles);
    if let Some(image) = initial
        && image.branch == d.branch
        && image.base == d.table
        && image.targets.len() == tags.len()
    {
        names
            .labels
            .initial_states(d.selector, d.first, &image.targets);
    }
    let mut labels = BTreeMap::<BlockId, Vec<String>>::new();
    for (tag, owners) in tags {
        if let [id] = owners[..] {
            labels.entry(id).or_default().push(format!("state_{tag}"));
        }
    }
    // A shared block writes back several previously read state fields.
    // Do not suggest that these are necessarily their original values.
    let mut joins = written.into_iter().filter(|(id, fields)| {
        program.cfg().block(*id).predecessors.len() >= 2
            && fields.intersection(&loads).take(4).count() == 4
    });
    if let Some((id, _)) = joins.next()
        && joins.next().is_none()
    {
        labels.entry(id).or_default().push("write_state".into());
    }
    for (id, mut options) in labels {
        if options.len() == 1 {
            names.labels.insert(id, options.pop()?);
        }
    }
    Some(())
}
