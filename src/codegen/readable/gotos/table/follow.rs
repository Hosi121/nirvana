//! Pull a shared case suffix after the switch. Only the switch's own
//! top-level edges may become breaks. A branch inside a loop still needs
//! its explicit label, even if the destination is the same.
use super::*;
use std::ops::Range;

struct Tail {
    range: Range<usize>,
    first: BlockId,
    exits: BTreeSet<BlockId>,
    needs_label: bool,
}

impl Switch {
    pub(super) fn share_follow(&mut self, routes: &Routes, entry: BlockId) {
        let Some(tail) = self.choose_tail(routes, entry) else {
            return;
        };
        let after = self.end;
        self.move_tail(&tail, after);
        if !tail.needs_label {
            self.omit_labels.insert(tail.first);
        }
        self.exits = tail
            .exits
            .into_iter()
            .map(|src| ((src, tail.first), Transfer::Break))
            .collect();
        if let Some((follow, src, prev)) = self.shared_successor(routes, entry, after - 1) {
            // Exchange two transfers. The original case now jumps to
            // this join and the first shared tail flows into it directly.
            self.move_tail(&follow, after);
            self.exits
                .insert((src, follow.first), Transfer::Fallthrough);
            self.exits
                .insert((prev, follow.first), Transfer::Goto(follow.first));
        }
    }

    // A loop which is replaced by a call can expose a new switch break.
    // Try one other predecessor of the same join. The loop-exit count is
    // only an upper bound. Both layouts still need the whole syntax check
    // and the second must actually save jumps after emitting the helpers.
    pub(super) fn sibling(&self, routes: &Routes, entry: BlockId) -> Option<Self> {
        let Event::Block(old) = *self.events.get(self.end)? else {
            return None;
        };
        let Event::Block(join) = *self.events.get(self.end + 1)? else {
            return None;
        };
        let exit = |src| {
            let &[(dst, edge)] = routes.get(&src)?.as_slice() else {
                return None;
            };
            (dst == join).then(|| self.exits.get(&(src, join)).copied().unwrap_or(edge))
        };
        let cost = self
            .exits
            .iter()
            .filter(|&(&(_, dst), edge)| dst == old && *edge == Transfer::Break)
            .count();
        if cost == 0
            || self.after_loops.len() <= cost
            || old == entry
            || exit(old) != Some(Transfer::Fallthrough)
        {
            return None;
        }
        let mut outer = None;
        let mut loop_exits = BTreeMap::<BlockId, BTreeSet<BlockId>>::new();
        for &event in &self.events[self.first..self.end] {
            match event {
                Event::Open(id) if self.after_loops.contains_key(&id) => outer = Some(id),
                Event::Close(id) if outer == Some(id) => outer = None,
                Event::Block(src) => {
                    let Some(header) = outer else { continue };
                    for &(dst, edge) in routes.get(&src)? {
                        if edge == Transfer::Goto(dst) {
                            loop_exits.entry(dst).or_default().insert(header);
                        }
                    }
                }
                _ => {}
            }
        }
        let (at, new, _) = self
            .events
            .iter()
            .enumerate()
            .skip(self.end + 2)
            .filter_map(|(i, e)| {
                let &Event::Block(id) = e else { return None };
                let possible = loop_exits.get(&id)?.len();
                (possible > cost && id != entry && exit(id) == Some(Transfer::Goto(join)))
                    .then_some((i, id, possible))
            })
            .max_by_key(|&(_, _, n)| n)?;
        let mut other = self.clone();
        other.events.swap(at, self.end);
        other.omit_labels.remove(&old);
        for (&(_, dst), edge) in &mut other.exits {
            if dst == old && *edge == Transfer::Break {
                *edge = Transfer::Goto(old);
            }
        }
        other.exits.insert((old, join), Transfer::Goto(join));
        other.exits.insert((new, join), Transfer::Fallthrough);
        Some(other)
    }

    fn move_tail(&mut self, tail: &Tail, old: usize) {
        let n = tail.range.len();
        self.end -= n;
        self.events[tail.range.start..old].rotate_left(n);
        self.cases = std::mem::take(&mut self.cases)
            .into_iter()
            .map(|(i, k)| (if i >= tail.range.end { i - n } else { i }, k))
            .collect();
    }

    // If the last unconditional jump goes to another shared case suffix,
    // keep both outside the case bodies without introducing another jump.
    fn shared_successor(
        &self,
        routes: &Routes,
        entry: BlockId,
        last: usize,
    ) -> Option<(Tail, BlockId, BlockId)> {
        let Event::Block(src) = self.events[last] else {
            return None;
        };
        let [(dst, Transfer::Goto(target))] = routes.get(&src)?.as_slice() else {
            return None;
        };
        let top = self.top()?;
        let start = *top.get(dst)?;
        if dst != target || *dst == entry || self.cases.contains_key(&start) {
            return None;
        }
        let end = *self.cases.range(start + 1..).next()?.0;
        let follow = self.check_tail(start..end, routes, &top)?;
        let Event::Block(prev) = self.events[start - 1] else {
            return None;
        };
        if !routes.get(&prev)?.contains(&(*dst, Transfer::Fallthrough))
            || self
                .exits
                .keys()
                .any(|(from, _)| top.get(from).is_some_and(|i| follow.range.contains(i)))
        {
            return None;
        }
        Some((follow, src, prev))
    }

    fn top(&self) -> Option<BTreeMap<BlockId, usize>> {
        let mut depth = 0usize;
        let mut top = BTreeMap::new();
        for i in self.first..self.end {
            if depth != 0 && self.cases.contains_key(&i) {
                return None;
            }
            match self.events[i] {
                Event::Open(_) => depth += 1,
                Event::Close(_) => depth = depth.checked_sub(1)?,
                Event::Block(id) if depth == 0 => {
                    top.insert(id, i);
                }
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        Some(top)
    }

    fn choose_tail(&self, routes: &Routes, entry: BlockId) -> Option<Tail> {
        let top = self.top()?;
        let mut popular = BTreeMap::<BlockId, usize>::new();
        for src in top.keys() {
            for &(target, kind) in routes.get(src)? {
                if kind == Transfer::Goto(target) && top.contains_key(&target) {
                    *popular.entry(target).or_default() += 1;
                }
            }
        }
        // Limit optional checking to the most frequently used destinations.
        let mut ranked = popular
            .into_iter()
            .filter(|(_, n)| *n >= 2)
            .collect::<Vec<_>>();
        ranked.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        ranked
            .into_iter()
            .take(16)
            .filter_map(|(target, _)| {
                let start = top[&target];
                if target == entry || self.cases.contains_key(&start) {
                    return None;
                }
                let end = *self.cases.range(start + 1..).next()?.0;
                self.check_tail(start..end, routes, &top)
            })
            // Only the first tail needs enough in-switch predecessors
            // to justify rerouting them to breaks. A second already
            // has an incoming edge from that now external first tail.
            .filter(|t| t.exits.len() >= 3)
            .max_by_key(|t| t.exits.len())
    }

    fn check_tail(
        &self,
        range: Range<usize>,
        routes: &Routes,
        top: &BTreeMap<BlockId, usize>,
    ) -> Option<Tail> {
        let Event::Block(first) = self.events[range.start] else {
            return None;
        };
        let Event::Block(prev) = self.events[range.start - 1] else {
            return None;
        };
        if !top.contains_key(&prev) || range.len() > 32 {
            return None;
        }
        // Keep every moved block in order, including the final terminal
        // transfer. No implicit edge can cross a moved boundary except
        // the fallthrough of the last block retained in the case.
        let inside = self.events[range.clone()]
            .iter()
            .map(|ev| match ev {
                Event::Block(id) => Some(*id),
                _ => None,
            })
            .collect::<Option<BTreeSet<_>>>()?;
        let mut needs_label = false;
        let mut exits = BTreeSet::new();
        for (&src, edges) in routes {
            for &(dst, kind) in edges {
                let boundary = inside.contains(&src) != inside.contains(&dst);
                if boundary
                    && kind != Transfer::Goto(dst)
                    && !(src == prev && dst == first && kind == Transfer::Fallthrough)
                {
                    return None;
                }
                if dst != first {
                    continue;
                }
                if top.contains_key(&src) && !inside.contains(&src) {
                    exits.insert(src);
                } else if kind == Transfer::Goto(dst) {
                    needs_label = true;
                }
            }
        }
        if !exits.contains(&prev) {
            return None;
        }
        Some(Tail {
            range,
            first,
            exits,
            needs_label,
        })
    }
}
