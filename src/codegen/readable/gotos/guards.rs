//! Short, single-entry stretches skipped by a forward conditional.
//! Place braces around the original blocks in situ. Every transfer
//! inside the stretch, including a loop break, keeps its destination.
use super::*;

mod private;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(super) struct Guards {
    pub start: BTreeMap<BlockId, bool>,
    pub end: BTreeSet<usize>,
    pub arms: BTreeMap<BlockId, private::Arm>,
    pub hidden: BTreeSet<BlockId>,
}

pub(super) struct Layout<'a> {
    pub events: &'a [Event],
    pub entry: BlockId,
    pub switch: Option<&'a table::Switch>,
    pub incoming: &'a BTreeMap<BlockId, usize>,
    pub labels: &'a BTreeSet<BlockId>,
}

impl Layout<'_> {
    pub fn guards(
        &self,
        program: &Program,
        targets: &impl Fn(BlockId) -> Vec<BlockId>,
        transfer: &impl Fn(BlockId, BlockId) -> Transfer,
    ) -> Guards {
        let mut result = Guards::default();
        let detached = private::Detached::find(self, targets, transfer);
        let mut next = 0;
        for (i, &event) in self.events.iter().enumerate() {
            let Event::Block(id) = event else { continue };
            if i < next {
                continue;
            }
            let block = program.cfg().block(id);
            let Control::Branch { condition, .. } =
                &program.instructions()[block.instructions.end - 1].control
            else {
                continue;
            };
            if needs_sequence(condition) {
                continue;
            }
            let [taken, other] = targets(id)[..] else {
                continue;
            };
            let (skip, body, invert) = match (transfer(id, taken), transfer(id, other)) {
                (Transfer::Goto(dst), Transfer::Fallthrough) if dst == taken => {
                    (taken, other, true)
                }
                (Transfer::Fallthrough, Transfer::Goto(dst)) if dst == other => {
                    (other, taken, false)
                }
                _ => continue,
            };
            if skip == self.entry
                || self.incoming.get(&skip) != Some(&1)
                || !self.labels.contains(&skip)
                || self.events.get(i + 1) != Some(&Event::Block(body))
            {
                continue;
            }
            if let Some(end) = self.end(program, i, skip) {
                result.start.insert(id, invert);
                result.end.insert(end);
                next = end;
            } else if let Some(arm) = detached.arm(program, id, skip, !invert, targets, transfer) {
                result.hidden.insert(skip);
                result.arms.insert(id, arm);
            }
        }
        result
    }

    fn end(&self, program: &Program, from: usize, target: BlockId) -> Option<usize> {
        let mut size = 0usize;
        for i in from + 1..=from + 7 {
            if self.switch.is_some_and(|s| s.is_boundary(i)) {
                return None;
            }
            let Event::Block(id) = *self.events.get(i)? else {
                return None;
            };
            if id == target {
                return (i > from + 1).then_some(i);
            }
            // No branch may enter between the test and its join.
            if self.labels.contains(&id) {
                return None;
            }
            for instruction in &program.instructions()[program.cfg().block(id).instructions.clone()]
            {
                size = size.checked_add(instruction.assignments.len() + 1)?;
                if size > 24 {
                    return None;
                }
            }
        }
        None
    }
}
