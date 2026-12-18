//! Bring a short out-of-line path next to its condition. Only move whole
//! blocks with a single direct predecessor and an explicit transfer at the
//! end. Step labels remain valid, including entries from the resume footer.
use super::*;

const MAX_BLOCKS: usize = 6;
const MAX_STEPS: usize = 32;

fn path<'a>(
    source: BlockId,
    candidates: &[Item],
    flow: &impl Fn(BlockId) -> BlockFlow<'a>,
    busy: &BTreeSet<BlockId>,
) -> Result<Option<Vec<BlockId>>, String> {
    let mut ids = Vec::new();
    let mut steps = 0;
    let mut previous = source;
    for item in candidates.iter().take(MAX_BLOCKS) {
        let Item::Block(id, None) = *item else { break };
        let f = flow(id);
        let shape = &f.function.shape;
        let cfg = shape.cfg();
        let block = cfg.block(id);
        steps += block.instructions.len();
        if steps > MAX_STEPS
            || busy.contains(&id)
            || id == source
            || id == cfg.entry()
            || block.predecessors != [previous]
        {
            break;
        }
        ids.push(id);
        let last = &shape.instructions()[block.instructions.end - 1];
        match &last.control {
            Control::Jump(target) if matches!(f.transfer(*target)?, Transfer::Goto(_)) => {
                return Ok(Some(ids));
            }
            Control::Branch { target, .. }
                if matches!(
                    (f.transfer(*target)?, f.transfer(block.end)?),
                    (Transfer::Goto(_), Transfer::Fallthrough)
                        | (Transfer::Fallthrough, Transfer::Goto(_))
                ) =>
            {
                ()
            }
            _ => break,
        }
        previous = id;
    }
    Ok(None)
}

pub(super) fn relocate<'a>(
    items: &[Item],
    flow: &impl Fn(BlockId) -> BlockFlow<'a>,
) -> Result<Option<Vec<Item>>, String> {
    let mut outer = BTreeMap::new();
    let mut depth = 0;
    let mut branches = Vec::new();
    for (position, &item) in items.iter().enumerate() {
        match item {
            Item::Loop(_) | Item::Block(_, Some(_)) => depth += 1,
            Item::EndLoop(_) | Item::EndIf => depth -= 1,
            Item::Block(id, None) => {
                if depth == 0 {
                    outer.insert(id, position);
                }
                if depth < MAX_DEPTH {
                    branches.push(id);
                }
            }
        }
    }
    let mut busy = BTreeSet::new();
    let mut moves = BTreeMap::new();
    for id in branches {
        if busy.contains(&id) {
            continue;
        }
        let Some(Split {
            explicit: target,
            invert,
            ..
        }) = flow(id).split()?
        else {
            continue;
        };
        let Some(&position) = outer.get(&target) else {
            continue;
        };
        if let Some(ids) = path(id, &items[position..], flow, &busy)? {
            busy.insert(id);
            busy.extend(ids.iter().copied());
            // A forward skip encloses the lexical path. Here the explicit
            // target becomes the body, so use the opposite condition.
            moves.insert(id, (!invert, ids));
        }
    }
    if moves.is_empty() {
        return Ok(None);
    }
    let mut result = Vec::with_capacity(items.len() + moves.len());
    for &item in items {
        if let Item::Block(id, None) = item
            && busy.contains(&id)
        {
            if let Some((invert, ids)) = moves.get(&id) {
                result.push(Item::Block(id, Some(*invert)));
                result.extend(ids.iter().map(|&to| Item::Block(to, None)));
                result.push(Item::EndIf);
            }
        } else {
            result.push(item);
        }
    }
    Ok(Some(result))
}
