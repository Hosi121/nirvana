//! Reconstruct the control of the completed switch. Never assume that
//! choosing a cut, moving an arm or reusing a break preserved its target.
use super::*;
use Event::*;

impl Switch {
    // Recover the dispatch map from the final case boundaries (including
    // arms which still start with a goto), and compare it to the original
    // ordered tests. Only side-effect-free equality tests may disappear.
    fn dispatch_matches(
        &self,
        program: &Program,
        original: &[Event],
        default: usize,
        routes: &Routes,
        labels: &BTreeSet<BlockId>,
    ) -> Option<BTreeSet<BlockId>> {
        let mut keys = BTreeMap::new();
        for &(key, dst) in &self.jumps {
            if !labels.contains(&dst)
                || self.omit_labels.contains(&dst)
                || keys.insert(key, dst).is_some()
            {
                return None;
            }
        }
        let Block(residual) = *original.get(default)? else {
            return None;
        };
        let mut fallback = None;
        for (&start, values) in &self.cases {
            if !(self.first..self.end).contains(&start) {
                return None;
            }
            let (Block(dst) | Open(dst)) = *self.events.get(start)? else {
                return None;
            };
            if values.is_empty() && fallback.replace(dst).is_some() {
                return None;
            }
            for &key in values {
                if keys.insert(key, dst).is_some() {
                    return None;
                }
            }
        }
        if fallback != Some(residual) || !self.cases.contains_key(&self.first) {
            return None;
        }
        let mut removed = BTreeSet::new();
        for i in self.first..=default {
            let Block(id) = *original.get(i)? else {
                return None;
            };
            let block = program.cfg().block(id);
            let steps = &program.instructions()[block.instructions.clone()];
            if steps.iter().any(|s| !s.assignments.is_empty()) || labels.contains(&id) {
                return None;
            }
            if i == default {
                if !matches!(steps.last()?.control, Control::Return(Expr::Register(r)) if r == self.selector)
                {
                    return None;
                }
                break;
            }
            let Control::Branch { condition, .. } = &steps.last()?.control else {
                return None;
            };
            let (r, key, equal) = test(condition)?;
            let edges = routes.get(&id)?;
            if r != self.selector
                || edges.len() != 2
                || keys.remove(&key) != Some(edges[equal].0)
                || original[i + 1] != Block(edges[1 - equal].0)
                || !removed.insert(id)
            {
                return None;
            }
        }
        (keys.is_empty() && removed.len() >= 3).then_some(removed)
    }

    // Walk the final syntax backwards. Each lexical continuation, loop
    // exit and switch break is known before any edge that can use it.
    // Reset fallthrough between cases. Gotos require a retained label.
    pub(super) fn check(
        &self,
        program: &Program,
        original: &[Event],
        default: usize,
        routes: &Routes,
        labels: &BTreeSet<BlockId>,
    ) -> Option<BTreeMap<BlockId, BlockId>> {
        if self.events.get(..self.first)? != original.get(..self.first)?
            || self.end > self.events.len()
        {
            return None;
        }
        let removed = self.dispatch_matches(program, original, default, routes, labels)?;
        let mut seen = BTreeSet::new();
        let mut loops = Vec::new();
        let mut next = None;
        let mut follow = None;
        let mut used = BTreeSet::new();
        let mut after_loops = BTreeMap::new();
        for (i, &event) in self.events.iter().enumerate().rev() {
            if i + 1 == self.end {
                if !loops.is_empty() {
                    return None;
                }
                follow = next;
                next = None;
            }
            match event {
                Close(id) => {
                    loops.push((id, next));
                    next = Some(id);
                }
                Open(id) => {
                    if loops.pop()?.0 != id || next != Some(id) {
                        return None;
                    }
                    if loops.is_empty()
                        && (self.first..self.end).contains(&i)
                        && let Some(target) = follow
                    {
                        after_loops.insert(id, target);
                    }
                }
                Block(id) => {
                    if !seen.insert(id) || removed.contains(&id) {
                        return None;
                    }
                    for &(dst, old) in routes.get(&id)? {
                        let edge = if let Some(&new) = self.exits.get(&(id, dst)) {
                            used.insert((id, dst));
                            new
                        } else {
                            old
                        };
                        let actual = match edge {
                            Transfer::Fallthrough => next,
                            Transfer::Continue => Some(loops.last()?.0),
                            Transfer::Break
                                if loops.is_empty() && (self.first..self.end).contains(&i) =>
                            {
                                follow
                            }
                            Transfer::Break => loops.last()?.1,
                            Transfer::Goto(label)
                                if labels.contains(&label)
                                    && !self.omit_labels.contains(&label) =>
                            {
                                Some(label)
                            }
                            Transfer::Goto(_) => None,
                        };
                        if actual != Some(dst) {
                            return None;
                        }
                    }
                    next = Some(id);
                }
            }
            if self.cases.contains_key(&i) {
                if !loops.is_empty() {
                    return None;
                }
                next = if i == self.first {
                    let Block(head) = original[i] else {
                        return None;
                    };
                    Some(head)
                } else {
                    None
                };
            }
        }
        (loops.is_empty()
            && used.len() == self.exits.len()
            && seen.len() + removed.len() == routes.len())
        .then_some(after_loops)
    }
}
