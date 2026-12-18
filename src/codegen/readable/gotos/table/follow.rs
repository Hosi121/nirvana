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
        let n = tail.range.len();
        let old = self.end;
        self.end -= n;
        self.events[tail.range.start..old].rotate_left(n);
        self.cases = std::mem::take(&mut self.cases)
            .into_iter()
            .map(|(i, k)| (if i >= tail.range.end { i - n } else { i }, k))
            .collect();
        if !tail.needs_label {
            self.omit_labels.insert(tail.first);
        }
        self.breaks = tail
            .exits
            .into_iter()
            .map(|src| (src, tail.first))
            .collect();
    }

    fn choose_tail(&self, routes: &Routes, entry: BlockId) -> Option<Tail> {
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
        if !exits.contains(&prev) || exits.len() < 3 {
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
