//! Analyses of the entry-reachable portion of a recovered CFG.
//!
//! Reachable unresolved edges prevent analysis: they could hide paths that
//! invalidate dominance or loop results. Unreachable blocks are retained in
//! the CFG but have no dominator sets in this analysis.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use super::dominance::DominatorTree;
use crate::control_flow::cfg::{BlockId, Cfg, Edge, Target};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NaturalLoop {
    pub header: BlockId,
    /// Sources of back edges to the header; multiple latches are merged.
    pub latches: BTreeSet<BlockId>,
    pub body: BTreeSet<BlockId>,
}

#[derive(Clone, Debug)]
pub struct ControlFlowAnalysis {
    reachable: BTreeSet<BlockId>,
    dominators: DominatorTree<BlockId>,
    natural_loops: Vec<NaturalLoop>,
    reducible: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnresolvedControlFlow {
    pub block: BlockId,
    pub edge: Edge,
}

impl fmt::Display for UnresolvedControlFlow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "cannot analyze: {} has unresolved {} edge to {:?}",
            self.block, self.edge.kind, self.edge.target
        )
    }
}

impl std::error::Error for UnresolvedControlFlow {}

/// Preserve the first unresolved edge in block order. Consumers that
/// only need a closed graph need not solve a dominance problem.
pub(crate) fn closed_reachable(cfg: &Cfg) -> Result<BTreeSet<BlockId>, UnresolvedControlFlow> {
    let reachable = cfg.reachable_blocks();
    for &id in &reachable {
        for &edge in &cfg.block(id).successors {
            if !matches!(edge.target, Target::Block(_)) {
                return Err(UnresolvedControlFlow { block: id, edge });
            }
        }
    }
    Ok(reachable)
}

pub(super) fn closed_edges<'a>(
    cfg: &'a Cfg,
    reachable: &'a BTreeSet<BlockId>,
) -> impl Iterator<Item = (usize, usize)> + 'a {
    reachable.iter().flat_map(move |&id| {
        cfg.block(id).successors.iter().map(move |edge| {
            let Target::Block(target) = edge.target else {
                unreachable!("validated graph")
            };
            (id.index(), target.index())
        })
    })
}

impl ControlFlowAnalysis {
    pub fn compute(cfg: &Cfg) -> Result<Self, UnresolvedControlFlow> {
        let reachable = closed_reachable(cfg)?;
        let dominators = DominatorTree::build(
            cfg.blocks().iter().map(|b| b.id).collect(),
            cfg.entry().index(),
            closed_edges(cfg, &reachable),
        );

        let mut loops: BTreeMap<BlockId, NaturalLoop> = BTreeMap::new();
        for &source in &reachable {
            for edge in &cfg.block(source).successors {
                let Target::Block(header) = edge.target else {
                    unreachable!()
                };
                if !dominators.dominates(header.index(), source.index()) {
                    continue;
                }
                let natural_loop = loops.entry(header).or_insert_with(|| NaturalLoop {
                    header,
                    latches: BTreeSet::new(),
                    body: BTreeSet::from([header]),
                });
                natural_loop.latches.insert(source);
                let mut pending = vec![source];
                while let Some(id) = pending.pop() {
                    // Do not traverse the header's incoming edges, including
                    // when a block jumps to itself.
                    if natural_loop.body.insert(id) {
                        pending.extend(
                            cfg.block(id)
                                .predecessors
                                .iter()
                                .copied()
                                .filter(|pred| reachable.contains(pred)),
                        );
                    }
                }
            }
        }

        // A flow graph is reducible iff removing every edge whose target
        // dominates its source leaves an acyclic graph. A topological sort
        // detects irreducible cycles even inside a single-entry outer loop.
        let mut indegree = vec![0usize; cfg.blocks().len()];
        for &source in &reachable {
            for edge in &cfg.block(source).successors {
                let Target::Block(target) = edge.target else {
                    unreachable!()
                };
                if !dominators.dominates(target.index(), source.index()) {
                    indegree[target.index()] += 1;
                }
            }
        }
        let mut pending: VecDeque<_> = reachable
            .iter()
            .copied()
            .filter(|id| indegree[id.index()] == 0)
            .collect();
        let mut visited = 0;
        while let Some(source) = pending.pop_front() {
            visited += 1;
            for edge in &cfg.block(source).successors {
                let Target::Block(target) = edge.target else {
                    unreachable!()
                };
                if !dominators.dominates(target.index(), source.index()) {
                    indegree[target.index()] -= 1;
                    if indegree[target.index()] == 0 {
                        pending.push_back(target);
                    }
                }
            }
        }

        let reducible = visited == reachable.len();
        Ok(Self {
            reachable,
            dominators,
            natural_loops: loops.into_values().collect(),
            reducible,
        })
    }

    pub fn reachable(&self) -> &BTreeSet<BlockId> {
        &self.reachable
    }

    pub fn dominators(&self, block: BlockId) -> Option<&BTreeSet<BlockId>> {
        self.dominators.path(block.index())
    }

    /// False when `block` is unreachable.
    pub fn dominates(&self, dominator: BlockId, block: BlockId) -> bool {
        self.dominators.dominates(dominator.index(), block.index())
    }

    /// None for the entry block and unreachable blocks.
    pub fn immediate_dominator(&self, block: BlockId) -> Option<BlockId> {
        self.dominators.immediate(block.index())
    }

    /// Natural loops only; irreducible cycles need not appear here.
    pub fn natural_loops(&self) -> &[NaturalLoop] {
        &self.natural_loops
    }

    pub fn is_reducible(&self) -> bool {
        self.reducible
    }
}
