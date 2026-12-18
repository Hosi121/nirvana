//! Post-dominance on finite paths to an explicit virtual exit.
//!
//! This is not a termination proof. Every reachable block must have a path to
//! a real terminal block; no synthetic exit edges are added to infinite SCCs.

use std::collections::BTreeSet;
use std::fmt;

use super::dominance::DominatorTree;
use crate::control_flow::analysis::{UnresolvedControlFlow, closed_edges, closed_reachable};
use crate::control_flow::cfg::{BlockId, Cfg};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum PostDomNode {
    Block(BlockId),
    Exit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PostDomError {
    Unresolved(UnresolvedControlFlow),
    NoExitPath(BTreeSet<BlockId>),
}

impl fmt::Display for PostDomError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unresolved(error) => error.fmt(f),
            Self::NoExitPath(blocks) => write!(f, "no path to a terminal block from {blocks:?}"),
        }
    }
}

impl std::error::Error for PostDomError {}

#[derive(Clone, Debug)]
pub struct PostDominators {
    tree: DominatorTree<PostDomNode>,
    exit: usize,
}

impl PostDominators {
    pub fn compute(cfg: &Cfg) -> Result<Self, PostDomError> {
        let reachable = closed_reachable(cfg).map_err(PostDomError::Unresolved)?;
        let exit = cfg.blocks().len();
        let mut labels: Vec<_> = cfg
            .blocks()
            .iter()
            .map(|b| PostDomNode::Block(b.id))
            .collect();
        labels.push(PostDomNode::Exit);

        // Reverse only edges in the entry-reachable graph. Connect the
        // virtual root to real terminals, never to a non-terminating SCC.
        let reversed = closed_edges(cfg, &reachable).map(|(a, b)| (b, a));
        let terminals = reachable
            .iter()
            .filter(|&&id| cfg.block(id).successors.is_empty())
            .map(|id| (exit, id.index()));
        let tree = DominatorTree::build(labels, exit, reversed.chain(terminals));
        let missing: BTreeSet<_> = reachable
            .into_iter()
            .filter(|id| !tree.contains(id.index()))
            .collect();
        if !missing.is_empty() {
            return Err(PostDomError::NoExitPath(missing));
        }
        Ok(Self { tree, exit })
    }

    // BlockId values from other graphs must not alias the virtual exit.
    pub fn post_dominators(&self, block: BlockId) -> Option<&BTreeSet<PostDomNode>> {
        if block.index() >= self.exit {
            return None;
        }
        self.tree.path(block.index())
    }

    pub fn post_dominates(&self, candidate: PostDomNode, block: BlockId) -> bool {
        let index = match candidate {
            PostDomNode::Exit => self.exit,
            PostDomNode::Block(id) if id.index() < self.exit => id.index(),
            _ => return false,
        };
        block.index() < self.exit && self.tree.dominates(index, block.index())
    }

    /// Exit denotes distinct return paths with no common real join block.
    pub fn immediate_post_dominator(&self, block: BlockId) -> Option<PostDomNode> {
        self.tree.immediate(block.index())
    }

    /// Closest common node on the finite exit paths of all supplied blocks.
    /// None for an empty list or a block outside this analysis.
    pub fn nearest_common_post_dominator(&self, blocks: &[BlockId]) -> Option<PostDomNode> {
        if blocks.iter().any(|id| id.index() >= self.exit) {
            return None;
        }
        self.tree.common(blocks.iter().map(|id| id.index()))
    }
}
