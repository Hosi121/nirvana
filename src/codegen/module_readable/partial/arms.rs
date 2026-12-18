//! Turn a forward skip into an if arm without moving or duplicating a step.
//! A resume label inside the arm still enters after the condition. The C
//! braces introduce neither initialized storage nor a new loop destination.
use super::*;

const MAX_DEPTH: usize = 3;
const MAX_BLOCKS: usize = 12;
const MAX_STEPS: usize = 64;

#[derive(Clone, Copy)]
pub(super) struct Arm {
    pub end: usize,
    pub invert: bool,
}

impl BlockFlow<'_> {
    pub(super) fn arm(
        &self,
        events: &[Event],
        at: usize,
        ends: &[usize],
    ) -> Result<Option<Arm>, String> {
        let shape = &self.function.shape;
        let cfg = shape.cfg();
        let block = cfg.block(self.from);
        let last = &shape.instructions()[block.instructions.end - 1];
        let Control::Branch { condition, target } = &last.control else {
            return Ok(None);
        };
        // Keep any reload through nv_resume explicit. Only a pure condition
        // can open a scope without an ordered-expression temporary.
        if ends.len() >= MAX_DEPTH
            || condition.uses_memory()
            || self
                .local
                .is_some_and(|p| p.register_steps.contains(&last.address))
        {
            return Ok(None);
        }
        let (skip, first, invert) = match (self.transfer(*target)?, self.transfer(block.end)?) {
            (Transfer::Goto(id), Transfer::Fallthrough) => (id, block.end, true),
            (Transfer::Fallthrough, Transfer::Goto(id)) => (id, *target, false),
            _ => return Ok(None),
        };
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
