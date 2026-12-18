//! Immediate dominators of a directed graph. Forward dominance and
//! finite-path post-dominance differ only in their edges and root.
//!
//! Intersect the already known ancestor paths in reverse postorder (the
//! [Cooper-Harvey-Kennedy algorithm](https://www.cs.tufts.edu/~nr/cs257/archive/keith-cooper/dom06.pdf)).
//! Each tentative parent precedes its child in that order, even while
//! multiple-entry loops are converging.
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::OnceLock;

#[derive(Clone, Debug)]
pub(super) struct DominatorTree<T> {
    labels: Vec<T>,
    parent: Vec<usize>,
    subtree: Vec<Range<usize>>,
    // The public API also exposes a borrowed set. Normal recovery only
    // asks ancestry and join queries, so materialize paths on demand.
    paths: Vec<OnceLock<BTreeSet<T>>>,
}

const UNKNOWN: usize = usize::MAX;

impl<T: Copy + Ord> DominatorTree<T> {
    pub(super) fn build(
        labels: Vec<T>,
        root: usize,
        edges: impl IntoIterator<Item = (usize, usize)>,
    ) -> Self {
        let n = labels.len();
        let mut next = vec![Vec::new(); n];
        let mut predecessors = vec![Vec::new(); n];
        for (a, b) in edges {
            next[a].push(b);
            predecessors[b].push(a);
        }
        let order = reverse_postorder(&next, root);
        let mut rank = vec![UNKNOWN; n];
        for (i, &v) in order.iter().enumerate() {
            rank[v] = i;
        }
        let mut parent = vec![UNKNOWN; n];
        parent[root] = root;
        loop {
            let mut changed = false;
            for &v in &order[1..] {
                // The DFS tree predecessor has already been visited, even
                // on the first pass. Unseen predecessors contribute later.
                let p = predecessors[v]
                    .iter()
                    .copied()
                    .filter(|&u| parent[u] != UNKNOWN)
                    .reduce(|a, b| intersect(a, b, &parent, &rank))
                    .expect("reachable non-root has a DFS predecessor");
                if parent[v] != p {
                    parent[v] = p;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Reserve a contiguous range for every subtree. Children consume
        // disjoint slices after the parent itself, in stable RPO order.
        let mut sizes = vec![1; n];
        for &v in order[1..].iter().rev() {
            sizes[parent[v]] += sizes[v];
        }
        let mut subtree = vec![0..0; n];
        subtree[root] = 0..1;
        for &v in &order[1..] {
            let first = subtree[parent[v]].end;
            subtree[parent[v]].end += sizes[v];
            subtree[v] = first..first + 1;
        }
        Self {
            labels,
            parent,
            subtree,
            paths: vec![OnceLock::new(); n],
        }
    }

    pub(super) fn contains(&self, v: usize) -> bool {
        self.parent.get(v).is_some_and(|&p| p != UNKNOWN)
    }

    pub(super) fn dominates(&self, a: usize, b: usize) -> bool {
        self.contains(b)
            && self
                .subtree
                .get(a)
                .is_some_and(|s| s.contains(&self.subtree[b].start))
    }

    pub(super) fn immediate(&self, v: usize) -> Option<T> {
        let p = *self.parent.get(v)?;
        if p == v {
            None
        } else {
            self.labels.get(p).copied()
        }
    }

    pub(super) fn path(&self, v: usize) -> Option<&BTreeSet<T>> {
        self.contains(v).then(|| {
            self.paths[v].get_or_init(|| {
                let mut u = v;
                let mut set = BTreeSet::new();
                loop {
                    set.insert(self.labels[u]);
                    if self.parent[u] == u {
                        return set;
                    }
                    u = self.parent[u];
                }
            })
        })
    }

    pub(super) fn common(&self, mut vertices: impl Iterator<Item = usize>) -> Option<T> {
        let mut ancestor = vertices.next()?;
        if !self.contains(ancestor) {
            return None;
        }
        for v in vertices {
            if !self.contains(v) {
                return None;
            }
            while !self.dominates(ancestor, v) {
                ancestor = self.parent[ancestor];
            }
        }
        Some(self.labels[ancestor])
    }
}

fn intersect(mut a: usize, mut b: usize, parent: &[usize], rank: &[usize]) -> usize {
    while a != b {
        if rank[a] > rank[b] {
            a = parent[a];
        } else {
            b = parent[b];
        }
    }
    a
}

fn reverse_postorder(graph: &[Vec<usize>], root: usize) -> Vec<usize> {
    let mut seen = vec![false; graph.len()];
    let mut stack = vec![(root, false)];
    let mut order = Vec::new();
    while let Some((v, leaving)) = stack.pop() {
        if leaving {
            order.push(v);
        } else if !seen[v] {
            seen[v] = true;
            stack.push((v, true));
            stack.extend(graph[v].iter().rev().map(|&next| (next, false)));
        }
    }
    order.reverse();
    order
}
