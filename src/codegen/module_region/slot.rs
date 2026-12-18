//! Entry-only slice starting at a destination in an initial-image table.
//! Predicted cases select the entry and stopping PCs. No table lookup or
//! computed branch in the slice is replaced with an assumed destination.
use super::*;

pub(super) struct Selection {
    pub entry: u64,
    pub table: u64,
    pub branch: u64,
    pub shared: BTreeSet<u64>,
}

type Body<'a> = BTreeMap<u64, &'a Instruction>;

pub(super) fn initial_target(
    module: &Module,
    table: &crate::jump_tables::Candidate,
    address: u64,
) -> Option<u64> {
    let bytes = table.width.bytes();
    let start = module.image.memory_offset(address, bytes)?;
    let mut word = [0; 8];
    word[..bytes].copy_from_slice(module.image.memory.get(start..start + bytes)?);
    let raw = u64::from_le_bytes(word);
    let offset = if table.signed {
        let shift = 64 - table.width.bits();
        ((raw << shift) as i64 >> shift) as u64
    } else {
        raw
    };
    Some(table.bias.wrapping_add(offset))
}

// Register-only vector instructions already have a complete, sequential
// IR expansion. Keep memory operations as exits: a vector preflight checks
// the full access and its alignment before even the first half can commit.
pub(super) fn register_only(v: &crate::x86::VectorInstruction) -> bool {
    v.memory.is_none()
        && v.assignments.iter().all(|a| {
            matches!(a.destination, crate::ir::Place::Register(_)) && !a.value.uses_memory()
        })
}

fn direct(i: &Instruction, through_effects: bool) -> [Option<u64>; 2] {
    let next = i.address().checked_add(u64::from(i.size()));
    let done = [None, None];
    match i {
        Instruction::Core(i) => match i.control {
            Control::Next => [next, None],
            Control::Jump(target) => [Some(target), None],
            Control::Branch { target, .. } => [Some(target), next],
            Control::Return(_) => done,
        },
        Instruction::ConditionalTransfer { .. } => [next, None],
        Instruction::Vector(v) if register_only(v) => [next, None],
        // A peer may reach shared code via a normal continuation. The
        // selected scalar view itself stops before such an effect.
        Instruction::Transfer { link, .. } if through_effects => [*link, None],
        Instruction::Vector(_)
        | Instruction::StoreString { .. }
        | Instruction::MoveString { .. }
        | Instruction::Divide { .. }
            if through_effects =>
        {
            [next, None]
        }
        _ => done,
    }
}

pub(super) fn select(module: &Module, body: &mut Body<'_>, slot: u64) -> Result<Selection, String> {
    let mut tables = module
        .jump_tables
        .iter()
        .filter(|t| body.contains_key(&t.branch));
    let table = tables.next().ok_or("no table in entry function")?;
    if tables.next().is_some() {
        return Err("region slot needs a unique table in the entry function".into());
    }
    if table.entries.len() > crate::jump_tables::MAX_ENTRIES
        || !matches!(
            body[&table.branch],
            Instruction::Transfer {
                target: Target::Value(_),
                link: None,
                ..
            }
        )
    {
        return Err("invalid region table".into());
    }
    let stride = table.width.bytes() as u64;
    let address = slot
        .checked_mul(stride)
        .and_then(|n| table.table.checked_add(n))
        .ok_or("region slot address overflow")?;
    let mut selected = None;
    let mut peers = BTreeSet::from([module.program.entry()]);
    for item in &table.entries {
        if item
            .address
            .checked_sub(table.table)
            .is_none_or(|d| d % stride != 0)
            || initial_target(module, table, item.address) != Some(item.target)
        {
            return Err("region table differs from the initial image".into());
        }
        if item.address == address {
            selected = Some(item.target);
        }
        peers.insert(item.target);
    }
    let entry = selected.ok_or("region slot absent from the initial table")?;
    if !body.contains_key(&entry) {
        return Err(format!(
            "region slot target {entry:#x} outside entry function"
        ));
    }
    peers.remove(&entry);

    // A resume load often joins normal flow at the very next instruction.
    // Retain the straight prefix up to its first split as one entry path.
    let mut prefix = BTreeSet::new();
    let mut cursor = entry;
    while !peers.contains(&cursor) && prefix.insert(cursor) {
        let Some(i) = body.get(&cursor).copied() else {
            break;
        };
        match i {
            Instruction::Core(core) if matches!(core.control, Control::Jump(_) | Control::Next) => {
            }
            Instruction::Vector(v) if register_only(v) => {}
            _ => break,
        }
        let [Some(next), None] = direct(i, false) else {
            break;
        };
        cursor = next;
    }
    // Stop at code reachable from the function or another case without
    // traversing this prefix. Visit each real instruction at most once per
    // walk. Unknown targets are exits, never inferred unreachable.
    let mut other = BTreeSet::new();
    let mut todo: Vec<_> = peers.into_iter().collect();
    while let Some(pc) = todo.pop() {
        if !prefix.contains(&pc)
            && other.insert(pc)
            && let Some(i) = body.get(&pc)
        {
            todo.extend(direct(i, true).into_iter().flatten());
        }
    }
    let mut shared = BTreeSet::new();
    let mut keep = BTreeSet::new();
    todo.push(entry);
    while let Some(pc) = todo.pop() {
        if !keep.insert(pc) {
            continue;
        }
        let i = body.get(&pc).ok_or("missing region slot instruction")?;
        if other.contains(&pc) {
            shared.insert(pc);
        } else {
            todo.extend(direct(i, false).into_iter().flatten());
        }
    }
    body.retain(|pc, _| keep.contains(pc));
    Ok(Selection {
        entry,
        table: table.table,
        branch: table.branch,
        shared,
    })
}
