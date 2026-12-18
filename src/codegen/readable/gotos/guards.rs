//! Group consecutive tests for the same destination. When they skip a
//! short, single-entry stretch, put braces around the original blocks in situ.
//! Transfers inside the stretch, including loop breaks, keep their targets.
use super::*;

mod private;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(super) struct Guards {
    pub start: BTreeMap<BlockId, Predicate>,
    /// End event -> number of nested guards sharing that join.
    pub end: BTreeMap<usize, usize>,
    pub arms: BTreeMap<BlockId, private::Arm>,
    pub hidden: BTreeSet<BlockId>,
    pub unreferenced: BTreeSet<BlockId>,
}

/// Each test is oriented towards its lexical successor. All must hold to
/// execute the body. Otherwise any failure jumps to the same destination.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Predicate {
    pub tests: Vec<(BlockId, bool)>,
    pub jump: Option<BlockId>,
}

impl Predicate {
    fn single(id: BlockId, invert: bool) -> Self {
        Self {
            tests: vec![(id, invert)],
            jump: None,
        }
    }

    pub fn render(
        &self,
        printer: &Printer<'_>,
        program: &Program,
        code: &mut String,
        indent: usize,
    ) -> Result<String, SequenceError> {
        let jumping = self.jump.is_some();
        let mut parts = Vec::with_capacity(self.tests.len());
        for &(id, invert) in &self.tests {
            let index = program.cfg().block(id).instructions.end - 1;
            let Control::Branch { condition, .. } = &program.instructions()[index].control else {
                unreachable!("planned branch")
            };
            // Each operand is sequence-free, so a later load remains
            // conditional on the outcomes of the previous tests.
            debug_assert!(!needs_sequence(condition));
            let text = printer.branch_guard(code, indent, condition, invert ^ jumping)?;
            if self.tests.len() == 1 {
                return Ok(text);
            }
            parts.push(format!("({text})"));
        }
        Ok(parts.join(if jumping { " || " } else { " && " }))
    }
}

struct Test {
    skip: BlockId,
    body: BlockId,
    invert: bool,
    short: bool,
}

// Keep compound conditions short. A single load is allowed in each
// operand because C short-circuits && and || from left to right.
fn short(condition: &Expr) -> bool {
    // Allow a byte at base + offset compared to a constant, without
    // admitting nested conditional expressions into a chain of tests.
    let mut pending = vec![condition];
    for _ in 0..7 {
        let Some(e) = pending.pop() else { return true };
        if matches!(e, Expr::Select { .. } | Expr::CheckMemory { .. }) {
            return false;
        }
        pending.extend(e.children().into_iter().flatten());
    }
    pending.is_empty()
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
        let test = |id| {
            let block = program.cfg().block(id);
            let Control::Branch { condition, .. } =
                &program.instructions()[block.instructions.end - 1].control
            else {
                return None;
            };
            if needs_sequence(condition) {
                return None;
            }
            let [taken, other] = targets(id)[..] else {
                return None;
            };
            let (skip, body, invert) = match (transfer(id, taken), transfer(id, other)) {
                (Transfer::Goto(dst), Transfer::Fallthrough) if dst == taken => {
                    (taken, other, true)
                }
                (Transfer::Fallthrough, Transfer::Goto(dst)) if dst == other => {
                    (other, taken, false)
                }
                _ => return None,
            };
            Some(Test {
                skip,
                body,
                invert,
                short: short(condition),
            })
        };
        let mut result = Guards::default();
        let detached = private::Detached::find(self, targets, transfer);
        let mut next = 0;
        for (i, &event) in self.events.iter().enumerate() {
            let Event::Block(id) = event else { continue };
            if i < next {
                continue;
            }
            let Some(Test {
                skip,
                mut body,
                invert,
                short,
            }) = test(id)
            else {
                continue;
            };
            let Some(&incoming) = self.incoming.get(&skip) else {
                continue;
            };
            if skip == self.entry
                || !self.labels.contains(&skip)
                || self.events.get(i + 1) != Some(&Event::Block(body))
            {
                continue;
            }
            // Only absorb a following test when it is reached exclusively
            // through this fallthrough. Never skip a statement or a case.
            let end = self.end(program, i, skip);
            let mut groups = vec![Predicate::single(id, invert)];
            let mut count = 1;
            while short && count < incoming.min(3) {
                let index = i + count;
                if self.events.get(index) != Some(&Event::Block(body))
                    || self.labels.contains(&body)
                    || body == self.entry
                    || self.switch.is_some_and(|s| s.is_boundary(index))
                {
                    break;
                }
                let Some(following) = test(body) else { break };
                if !following.short
                    || following.skip != skip
                    || self.events.get(index + 1) != Some(&Event::Block(following.body))
                {
                    break;
                }
                let steps = &program.instructions()[program.cfg().block(body).instructions.clone()];
                if steps.iter().all(|step| step.assignments.is_empty()) {
                    groups
                        .last_mut()
                        .unwrap()
                        .tests
                        .push((body, following.invert));
                } else if end.is_some() {
                    // Keep every assignment (including a possibly faulting
                    // load) under the previous guard and before this test.
                    groups.push(Predicate::single(body, following.invert));
                } else {
                    break;
                }
                count += 1;
                body = following.body;
            }
            if let Some(end) = end {
                result.end.insert(end, groups.len());
                if incoming == count {
                    result.unreferenced.insert(skip);
                }
                next = end;
            } else if count > 1 {
                debug_assert_eq!(groups.len(), 1);
                groups[0].jump = Some(skip);
                next = i + count;
            } else {
                if incoming == 1
                    && let Some(arm) = detached.arm(program, id, skip, !invert, targets, transfer)
                {
                    result.hidden.insert(skip);
                    result.arms.insert(id, arm);
                }
                continue;
            }
            for group in groups {
                result
                    .hidden
                    .extend(group.tests.iter().skip(1).map(|t| t.0));
                result.start.insert(group.tests[0].0, group);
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
            if id == self.entry || self.labels.contains(&id) {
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
