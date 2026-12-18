//! Each block keeps its original steps and explicit transfers. An if
//! replaces the two transfers at one pure branch. Validate its two lexical
//! successors (including the skip) before giving the plan to the printer.
use super::*;
use std::collections::BTreeSet;

mod check;
mod placement;
mod private;
pub(super) use placement::place;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Item {
    Loop(BlockId),
    EndLoop(BlockId),
    Block(BlockId, Option<bool>), // Some(invert) opens an if
    EndIf,
}

pub(super) fn plan<'a>(
    function: &FunctionPlan,
    events: &[Event],
    flow: &impl Fn(BlockId) -> BlockFlow<'a>,
) -> Result<Vec<Item>, String> {
    let mut items = Vec::with_capacity(events.len());
    let mut ends = Vec::new();
    for (position, event) in events.iter().enumerate() {
        while ends.last() == Some(&position) {
            ends.pop();
            items.push(Item::EndIf);
        }
        items.push(match *event {
            Event::Open(id) => Item::Loop(id),
            Event::Close(id) => Item::EndLoop(id),
            Event::Block(id) => {
                let arm = flow(id).arm(events, position, &ends)?;
                if let Some(a) = arm {
                    ends.push(a.end);
                }
                Item::Block(id, arm.map(|a| a.invert))
            }
        });
    }
    if let Some(candidate) = private::relocate(&items, flow)?
        && check::valid(function, &candidate, flow)
    {
        return Ok(candidate);
    }
    if check::valid(function, &items, flow) {
        return Ok(items);
    }
    // Keep the original checked loops and all explicit branches.
    Ok(events
        .iter()
        .map(|event| match *event {
            Event::Open(id) => Item::Loop(id),
            Event::Close(id) => Item::EndLoop(id),
            Event::Block(id) => Item::Block(id, None),
        })
        .collect())
}
const MAX_DEPTH: usize = 3;
const MAX_BLOCKS: usize = 12;
const MAX_STEPS: usize = 64;

#[derive(Clone, Copy)]
struct Arm {
    end: usize,
    invert: bool,
}

struct Split {
    explicit: BlockId,
    implicit: u64,
    invert: bool,
}

impl BlockFlow<'_> {
    fn split(&self) -> Result<Option<Split>, String> {
        let shape = &self.function.shape;
        let cfg = shape.cfg();
        let block = cfg.block(self.from);
        let last = &shape.instructions()[block.instructions.end - 1];
        let Control::Branch { condition, target } = &last.control else {
            return Ok(None);
        };
        // Keep any reload through nv_resume explicit. Only a pure condition
        // can open a scope without an ordered-expression temporary.
        if condition.uses_memory()
            || self
                .local
                .is_some_and(|p| p.register_steps.contains(&last.address))
        {
            return Ok(None);
        }
        let (explicit, implicit, invert) =
            match (self.transfer(*target)?, self.transfer(block.end)?) {
                (Transfer::Goto(id), Transfer::Fallthrough) => (id, block.end, true),
                (Transfer::Fallthrough, Transfer::Goto(id)) => (id, *target, false),
                _ => return Ok(None),
            };
        Ok(Some(Split {
            explicit,
            implicit,
            invert,
        }))
    }

    fn arm(&self, events: &[Event], at: usize, ends: &[usize]) -> Result<Option<Arm>, String> {
        if ends.len() >= MAX_DEPTH {
            return Ok(None);
        }
        let Some(Split {
            explicit: skip,
            implicit: first,
            invert,
        }) = self.split()?
        else {
            return Ok(None);
        };
        let cfg = self.function.shape.cfg();
        // Both lexical successors must match their exact CFG destinations.
        // An Open/Close event between them would cross a loop boundary.
        let limit = ends.last().copied().unwrap_or(events.len() - 1);
        let mut members = Vec::new();
        let mut steps = 0;
        for (position, event) in events[..=limit]
            .iter()
            .enumerate()
            .skip(at + 1)
            .take(MAX_BLOCKS + 1)
        {
            let Event::Block(id) = *event else { break };
            if id == skip {
                if members.is_empty()
                    || members.iter().any(|&member| {
                        cfg.block(member)
                            .predecessors
                            .iter()
                            .any(|p| *p != self.from && !members.contains(p))
                    })
                {
                    return Ok(None);
                }
                return Ok(Some(Arm {
                    end: position,
                    invert,
                }));
            }
            let item = cfg.block(id);
            if members.is_empty() && item.start != first {
                break;
            }
            steps += item.instructions.len();
            if steps > MAX_STEPS {
                break;
            }
            members.push(id);
        }
        Ok(None)
    }
}
