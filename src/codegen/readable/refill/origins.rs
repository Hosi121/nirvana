//! Naming evidence across loop joins. A name may flow around a cycle only
//! if it has a seed and every path into it agrees on the same origin.
//! No executable copy is removed or load forwarded by this analysis.
use super::*;

#[derive(Default)]
pub(super) struct Origins {
    pub seeds: BTreeMap<usize, usize>,
    pub unknown: BTreeSet<usize>,
    uses: BTreeMap<usize, Vec<usize>>,
}

impl Origins {
    pub fn link(&mut self, input: usize, output: usize) {
        self.uses.entry(input).or_default().push(output);
    }

    pub fn solve(mut self) -> BTreeMap<usize, usize> {
        let mut pending = self.seeds.keys().copied().collect::<Vec<_>>();
        // Spread one tentative origin per register. On disagreement the
        // entire downstream set will be discarded, including back edges.
        while let Some(id) = pending.pop() {
            let seed = self.seeds[&id];
            for &next in self.uses.get(&id).into_iter().flatten() {
                match self.seeds.entry(next) {
                    std::collections::btree_map::Entry::Vacant(slot) => {
                        slot.insert(seed);
                        pending.push(next);
                    }
                    std::collections::btree_map::Entry::Occupied(slot) => {
                        if *slot.get() != seed {
                            self.unknown.insert(next);
                        }
                    }
                }
            }
        }
        // Missing definitions and cycles without a seed also taint users.
        self.unknown.extend(
            self.uses
                .keys()
                .filter(|r| !self.seeds.contains_key(r))
                .copied(),
        );
        pending.extend(self.unknown.iter().copied());
        while let Some(id) = pending.pop() {
            self.seeds.remove(&id);
            for &next in self.uses.get(&id).into_iter().flatten() {
                if self.unknown.insert(next) {
                    pending.push(next);
                }
            }
        }
        self.seeds
    }
}

pub(super) fn inputs(defs: &Defs<'_>, params: &[Reg]) -> BTreeMap<usize, usize> {
    let mut origins = Origins::default();
    for &Reg(id) in params {
        if defs.values.contains_key(&id) {
            origins.unknown.insert(id);
        } else {
            origins.seeds.insert(id, id);
        }
    }
    for (&id, values) in &defs.values {
        for value in values {
            if let Expr::Register(r) = value {
                origins.link(r.0, id);
            } else {
                origins.unknown.insert(id);
            }
        }
    }
    origins.solve()
}
