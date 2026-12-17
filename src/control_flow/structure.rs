//! CFG-to-structured-tree recovery with bounded static code duplication.
//! Multi-exit loop tails are placed before breaks to a common follow block.
//! Transfers across nested loops retain their lexical target in the tree.

use std::collections::BTreeSet;
use std::fmt;

use crate::control_flow::analysis::ControlFlowAnalysis;
use crate::control_flow::cfg::{Address, BlockId, Target};
use crate::control_flow::join::ForwardDag;
use crate::control_flow::postdom::{PostDomNode, PostDominators};
use crate::control_flow::structure_verify::{self, StructureEvidence, ValidationError};
use crate::model::ir::{
    Assignment, Control, Execution, ExecutionError, Expr, Machine, Program, RunReport, Stop,
};

mod follow_candidates;
mod placement_candidates;
mod split;

#[cfg(test)]
mod audit_tests;
#[cfg(test)]
mod model_trial_tests;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Node {
    Evaluate(Expr),
    Step {
        address: Address,
        assignments: Vec<Assignment>,
    },
    If {
        condition: Expr,
        taken: Vec<Node>,
        not_taken: Vec<Node>,
    },
    Loop(Vec<Node>),
    Break,
    Continue,
    /// Break the loop `levels` enclosing loops beyond the innermost loop.
    /// Recovered trees only use positive levels here.
    BreakOuter {
        levels: usize,
    },
    /// Continue the loop `levels` enclosing loops beyond the innermost loop.
    ContinueOuter {
        levels: usize,
    },
    Return(Expr),
}

#[derive(Clone, Debug)]
pub struct StructuredFunction {
    register_count: usize,
    body: Vec<Node>,
    stats: StructureStats,
    evidence: StructureEvidence,
    split_evidence: Option<SplitEvidence>,
    split_sites: Vec<SplitSite>,
    split_redirects: Vec<SplitRedirect>,
}

/// Provenance for bounded entry-region splitting. The final AST uses original PCs and
/// is independently checked against the untouched source program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SplitEvidence {
    /// Original instruction owning the first redirected edge.
    pub redirected_from: Address,
    /// Original instruction owning the first copied entry.
    pub copied_entry: Address,
    /// Original steps cloned across all proposals in the accepted path.
    pub copied_steps: usize,
    /// Global proposal count, including failed alternatives and earlier stages.
    pub attempted_candidates: usize,
}

/// Source-PC anchors for one stage. Synthetic routing keeps its original
/// instruction owner; it never becomes an observable source Step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SplitSite {
    pub redirected_from: Address,
    pub copied_entry: Address,
    pub copied_steps: usize,
}

/// Source instruction owners for every redirected edge. Several edges may
/// enter the same copied region; its original steps are charged once per stage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SplitRedirect {
    /// Zero-based index into `StructuredFunction::split_sites()`.
    pub stage: usize,
    pub redirected_from: Address,
    pub copied_entry: Address,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StructureStats {
    pub unique_blocks: usize,
    pub emitted_block_copies: usize,
    pub extra_block_copies: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StructureError {
    Irreducible,
    CopyLimit { block: BlockId, limit: usize },
    StepLimit { limit: usize },
    MissingLoopFollow(BlockId),
    NonlocalLoopTransfer(BlockId),
    MissingJoin(BlockId),
    UncoveredBlocks,
    LoopLabelsUnavailable,
    Validation(ValidationError),
}

impl StructureError {
    /// A larger copy allowance cannot change the source-size gate on
    /// multi-entry splitting. Other failures can depend on placement.
    pub(crate) fn can_retry_with_more_copies(&self, program: &Program) -> bool {
        !matches!(self, Self::Irreducible) || split::bounded(program)
    }
}

impl fmt::Display for StructureError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Irreducible => f.write_str("irreducible control flow"),
            Self::CopyLimit { block, limit } => {
                write!(f, "{block} exceeds the static copy limit of {limit}")
            }
            Self::StepLimit { limit } => write!(
                f,
                "structured steps exceed the total copy budget of {limit}"
            ),
            Self::MissingLoopFollow(id) => write!(f, "no supported common follow for loop at {id}"),
            Self::NonlocalLoopTransfer(id) => write!(f, "nonlocal loop transfer to {id}"),
            Self::MissingJoin(id) => write!(f, "no supported post-dominance join for {id}"),
            Self::LoopLabelsUnavailable => f.write_str("loop transfer label planning unavailable"),
            Self::UncoveredBlocks => {
                f.write_str("structured tree does not cover every reachable block")
            }
            Self::Validation(error) => write!(f, "structured-flow validation failed: {error}"),
        }
    }
}

impl std::error::Error for StructureError {}

#[derive(Clone)]
struct LoopContext {
    header: BlockId,
    body: BTreeSet<BlockId>,
    exits: BTreeSet<BlockId>,
    follow: Option<BlockId>,
}

struct Builder<'a, 'b> {
    program: &'a Program,
    analysis: &'a ControlFlowAnalysis,
    postdom: Option<&'a PostDominators>,
    visited: BTreeSet<BlockId>,
    copies: Vec<usize>,
    copy_limit: usize,
    step_limit: usize,
    remaining_steps: usize,
    forward_dag: Option<ForwardDag>,
    plans: BuildPlans<'b>,
}

#[derive(Default)]
struct BuildPlans<'a> {
    follow: Option<&'a mut follow_candidates::FollowPlan>,
    placement: Option<&'a mut placement_candidates::PlacementPlan>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum RecoveryPolicy {
    Established,
    Extended,
}

impl StructuredFunction {
    pub fn recover(program: &Program) -> Result<Self, StructureError> {
        Self::recover_with_copy_limit(program, 2)
    }

    /// Bound static growth independently of the number of dynamic executions.
    /// A limit of one disables duplication; zero refuses every block.
    pub fn recover_with_copy_limit(
        program: &Program,
        copy_limit: usize,
    ) -> Result<Self, StructureError> {
        Self::recover_with_step_limit(program, copy_limit, usize::MAX)
    }

    /// Bound the total original steps before cloning a block's assignments.
    /// This permits shared return tails while keeping whole-body growth finite.
    pub fn recover_with_step_limit(
        program: &Program,
        copy_limit: usize,
        step_limit: usize,
    ) -> Result<Self, StructureError> {
        Self::recover_with_policy(program, copy_limit, step_limit, RecoveryPolicy::Extended)
    }

    fn recover_with_policy(
        program: &Program,
        copy_limit: usize,
        step_limit: usize,
        policy: RecoveryPolicy,
    ) -> Result<Self, StructureError> {
        let analysis = ControlFlowAnalysis::compute(program.cfg()).expect("validated program CFG");
        if !analysis.is_reducible() {
            return split::recover(program, &analysis, copy_limit, step_limit, policy)
                .ok_or(StructureError::Irreducible);
        }
        let postdom = PostDominators::compute(program.cfg()).ok();
        let selected =
            Self::recover_reducible(program, copy_limit, step_limit, &analysis, postdom.as_ref());
        match selected {
            Ok(function) => Ok(function),
            Err(reason) if policy == RecoveryPolicy::Extended && copy_limit > 0 => {
                Self::recover_with_placement_candidates(
                    program,
                    copy_limit,
                    step_limit,
                    &analysis,
                    postdom.as_ref(),
                    Some,
                )
                .ok_or(reason)
            }
            Err(reason) => Err(reason),
        }
    }

    fn recover_reducible(
        program: &Program,
        copy_limit: usize,
        step_limit: usize,
        analysis: &ControlFlowAnalysis,
        postdom: Option<&PostDominators>,
    ) -> Result<Self, StructureError> {
        let baseline =
            Self::recover_using(program, copy_limit, step_limit, analysis, postdom, false);
        // The existing strategy already minimizes copies in this case. Avoid
        // extra analysis and keep its established layout unchanged.
        if matches!(&baseline, Ok(function) if function.stats.extra_block_copies == 0)
            || copy_limit == 0
        {
            return baseline;
        }
        let proposed =
            Self::recover_using(program, copy_limit, step_limit, analysis, postdom, true);
        match (baseline, proposed) {
            (Ok(old), Ok(new))
                if new.stats.emitted_block_copies <= old.stats.emitted_block_copies
                    && new.evidence.compared_copies <= old.evidence.compared_copies
                    && (new.stats.emitted_block_copies < old.stats.emitted_block_copies
                        || new.evidence.compared_copies < old.evidence.compared_copies) =>
            {
                Ok(new)
            }
            (Ok(old), _) => Ok(old),
            (Err(_), Ok(new)) => Ok(new),
            (Err(reason), Err(_)) => Err(reason),
        }
    }

    fn recover_using(
        program: &Program,
        copy_limit: usize,
        step_limit: usize,
        analysis: &ControlFlowAnalysis,
        postdom: Option<&PostDominators>,
        forward_joins: bool,
    ) -> Result<Self, StructureError> {
        Self::recover_using_plans(
            program,
            copy_limit,
            step_limit,
            analysis,
            postdom,
            forward_joins,
            BuildPlans::default(),
        )
    }

    fn recover_using_plans(
        program: &Program,
        copy_limit: usize,
        step_limit: usize,
        analysis: &ControlFlowAnalysis,
        postdom: Option<&PostDominators>,
        forward_joins: bool,
        plans: BuildPlans<'_>,
    ) -> Result<Self, StructureError> {
        let mut builder = Builder {
            program,
            analysis,
            // Lack of real exits must not invent joins. Simple infinite loops
            // can still be reconstructed without using post-dominance.
            postdom,
            visited: BTreeSet::new(),
            copies: vec![0; program.cfg().blocks().len()],
            copy_limit,
            step_limit,
            remaining_steps: step_limit,
            forward_dag: forward_joins.then(|| ForwardDag::new(program.cfg(), analysis)),
            plans,
        };
        let body = builder.region(program.cfg().entry(), None, &[], None)?;
        if &builder.visited != builder.analysis.reachable() {
            return Err(StructureError::UncoveredBlocks);
        }
        let emitted_block_copies = builder.copies.iter().sum();
        let stats = StructureStats {
            unique_blocks: builder.visited.len(),
            emitted_block_copies,
            extra_block_copies: emitted_block_copies - builder.visited.len(),
        };
        let evidence =
            structure_verify::validate(program, &body).map_err(StructureError::Validation)?;
        Ok(Self {
            register_count: program.register_count(),
            body,
            stats,
            evidence,
            split_evidence: None,
            split_sites: Vec::new(),
            split_redirects: Vec::new(),
        })
    }

    pub fn body(&self) -> &[Node] {
        &self.body
    }

    pub fn stats(&self) -> StructureStats {
        self.stats
    }

    /// Exact instruction/AST control correspondence checked independently of
    /// the builder. This does not certify subsequent C rendering transforms.
    pub fn evidence(&self) -> StructureEvidence {
        self.evidence
    }

    pub fn split_evidence(&self) -> Option<SplitEvidence> {
        self.split_evidence
    }

    pub fn split_sites(&self) -> &[SplitSite] {
        &self.split_sites
    }

    pub fn split_redirects(&self) -> &[SplitRedirect] {
        &self.split_redirects
    }

    pub fn execute(&self, input: &[u64], step_limit: usize) -> Result<Execution, ExecutionError> {
        self.execute_with_memory(input, 0, &[], step_limit)
    }

    pub fn execute_with_memory(
        &self,
        input: &[u64],
        memory_base: u64,
        memory: &[u8],
        step_limit: usize,
    ) -> Result<Execution, ExecutionError> {
        self.run_with_memory(input, memory_base, memory, step_limit)?
            .into_execution()
    }

    pub fn run_with_memory(
        &self,
        input: &[u64],
        memory_base: u64,
        memory: &[u8],
        step_limit: usize,
    ) -> Result<RunReport, ExecutionError> {
        let mut machine =
            Machine::with_memory(self.register_count, input, memory_base, memory, step_limit)?;
        let result = match execute_nodes(&self.body, &mut machine) {
            Ok(Signal::Return(value)) => Ok(value),
            Err(stop) => Err(stop),
            _ => unreachable!("recovered function must return or exhaust its step limit"),
        };
        Ok(machine.finish(result))
    }
}

impl Builder<'_, '_> {
    fn block_at(&self, address: Address) -> BlockId {
        self.program
            .cfg()
            .block_at(address)
            .expect("validated branch destination")
    }

    fn boundary(target: BlockId, contexts: &[LoopContext]) -> Option<Node> {
        for (levels, context) in contexts.iter().rev().enumerate() {
            if target == context.header {
                return Some(if levels == 0 {
                    Node::Continue
                } else {
                    Node::ContinueOuter { levels }
                });
            }
            if Some(target) == context.follow {
                return Some(if levels == 0 {
                    Node::Break
                } else {
                    Node::BreakOuter { levels }
                });
            }
        }
        None
    }

    fn region(
        &mut self,
        mut current: BlockId,
        stop: Option<BlockId>,
        contexts: &[LoopContext],
        entering: Option<BlockId>,
    ) -> Result<Vec<Node>, StructureError> {
        let mut nodes = Vec::new();
        let mut entering = entering;
        loop {
            if Some(current) == stop {
                return Ok(nodes);
            }
            if entering != Some(current) {
                if let Some(transfer) = Self::boundary(current, contexts) {
                    nodes.push(transfer);
                    return Ok(nodes);
                }
                if let Some(context) = contexts.last()
                    && !context.body.contains(&current)
                {
                    if !context.exits.contains(&current) {
                        return Err(StructureError::NonlocalLoopTransfer(current));
                    }
                    // Recover the selected exit in its original CFG scope,
                    // then account for moving it inside the current tree loop.
                    // Transfers local to loops in the tail keep their target;
                    // transfers to an enclosing loop cross one extra loop.
                    let mut tail = self.region(
                        current,
                        context.follow,
                        &contexts[..contexts.len() - 1],
                        None,
                    )?;
                    enclose_tail(&mut tail, 0);
                    if !always_transfers(&tail) {
                        tail.push(Node::Break);
                    }
                    nodes.extend(tail);
                    return Ok(nodes);
                }
            }

            if let Some(natural_loop) = self
                .analysis
                .natural_loops()
                .iter()
                .find(|natural_loop| natural_loop.header == current)
                .cloned()
                && entering != Some(current)
            {
                let mut exits = BTreeSet::new();
                for &member in &natural_loop.body {
                    for edge in &self.program.cfg().block(member).successors {
                        let Target::Block(target) = edge.target else {
                            unreachable!()
                        };
                        if !natural_loop.body.contains(&target) {
                            exits.insert(target);
                        }
                    }
                }
                let normal_follow = match exits.len() {
                    0 => Ok(None),
                    1 => Ok(exits.first().copied()),
                    _ => {
                        let destinations: Vec<_> = exits.iter().copied().collect();
                        match self.postdom.as_ref().and_then(|postdom| {
                            postdom.nearest_common_post_dominator(&destinations)
                        }) {
                            Some(PostDomNode::Block(follow))
                                if !natural_loop.body.contains(&follow) =>
                            {
                                Ok(Some(follow))
                            }
                            Some(PostDomNode::Exit) => Ok(None),
                            // Keep distinct divergent/returning exits inside
                            // the loop as separately validated tails. No
                            // synthetic exit edge or shared follow is needed.
                            None if self.postdom.is_none() => Ok(None),
                            _ => Err(StructureError::MissingLoopFollow(current)),
                        }
                    }
                };
                let normal_follow = if exits.len() > 1
                    && let Some(dag) = &mut self.forward_dag
                {
                    // Exit routes can share a tail before an outer backedge,
                    // even when finite-path post-dominance is unavailable or
                    // selects a later follow. Keep the search outside this
                    // loop and inside its active parent's lexical scope, if
                    // present. At top level a shared follow may be a separate
                    // non-returning loop rather than a real exit.
                    dag.common_join_all(exits.iter().copied(), stop, |id| {
                        contexts
                            .last()
                            .is_none_or(|parent| parent.body.contains(&id))
                            && !natural_loop.body.contains(&id)
                            && Self::boundary(id, contexts).is_none()
                    })
                    .map(|follow| Ok(Some(follow)))
                    .unwrap_or(normal_follow)
                } else {
                    normal_follow
                };
                let proposed_follow = if let Some(plan) = &mut self.plans.follow {
                    plan.select(current, &exits, contexts, normal_follow)
                } else {
                    normal_follow
                };
                let follow = if let Some(plan) = &mut self.plans.placement {
                    plan.loop_follow(current, &exits, contexts, proposed_follow)?
                } else {
                    proposed_follow?
                };
                let mut nested = contexts.to_vec();
                nested.push(LoopContext {
                    header: current,
                    body: natural_loop.body,
                    exits,
                    follow,
                });
                let body = self.region(current, None, &nested, Some(current))?;
                nodes.push(Node::Loop(body));
                if let Some(follow) = follow {
                    current = follow;
                    continue;
                }
                return Ok(nodes);
            }
            entering = None;
            if self.copies[current.index()] >= self.copy_limit {
                return Err(StructureError::CopyLimit {
                    block: current,
                    limit: self.copy_limit,
                });
            }
            self.copies[current.index()] += 1;
            self.visited.insert(current);
            let block = self.program.cfg().block(current);
            self.remaining_steps = self
                .remaining_steps
                .checked_sub(block.instructions.len())
                .ok_or(StructureError::StepLimit {
                    limit: self.step_limit,
                })?;
            for instruction in &self.program.instructions()[block.instructions.clone()] {
                nodes.push(Node::Step {
                    address: instruction.address,
                    assignments: instruction.assignments.clone(),
                });
            }
            let last = &self.program.instructions()[block.instructions.end - 1];
            match &last.control {
                Control::Return(value) => {
                    nodes.push(Node::Return(value.clone()));
                    return Ok(nodes);
                }
                Control::Next => current = self.block_at(last.address + u64::from(last.size)),
                Control::Jump(target) => current = self.block_at(*target),
                Control::Branch { condition, target } => {
                    let taken = self.block_at(*target);
                    let not_taken = self.block_at(last.address + u64::from(last.size));
                    if taken == not_taken {
                        nodes.push(Node::Evaluate(condition.clone()));
                        current = taken;
                        continue;
                    }
                    let taken_transfer = Self::boundary(taken, contexts);
                    let not_transfer = Self::boundary(not_taken, contexts);
                    if taken_transfer.is_some() || not_transfer.is_some() {
                        let taken_ends = taken_transfer.is_some();
                        let not_ends = not_transfer.is_some();
                        nodes.push(Node::If {
                            condition: condition.clone(),
                            taken: taken_transfer.into_iter().collect(),
                            not_taken: not_transfer.into_iter().collect(),
                        });
                        if taken_ends && not_ends {
                            return Ok(nodes);
                        }
                        current = if taken_ends { not_taken } else { taken };
                        continue;
                    }
                    let strict_join = match self
                        .postdom
                        .as_ref()
                        .and_then(|postdom| postdom.immediate_post_dominator(current))
                    {
                        Some(PostDomNode::Block(join)) => Some(join),
                        Some(PostDomNode::Exit) => None,
                        // A divergent arm makes finite-exit post-dominance
                        // unavailable. Recover each arm to its own terminal
                        // or loop boundary within the existing copy budget;
                        // the finished tree still needs exact validation.
                        None if self.postdom.is_none() => None,
                        None => return Err(StructureError::MissingJoin(current)),
                    };
                    let join = if let Some(dag) = &mut self.forward_dag {
                        let scope = contexts.last().map(|context| &context.body);
                        let mut candidate =
                            dag.common_join(taken, not_taken, stop.or(strict_join), scope);
                        if candidate.is_none() && stop.is_none() && strict_join.is_some() {
                            // Finite-path post-dominance can cross a backedge.
                            // If that inferred stop hides a shared latch, try
                            // the forward DAG within the same loop scope.
                            // Explicit lexical stops and visit budgets remain.
                            candidate = dag.common_join(taken, not_taken, None, scope);
                        }
                        candidate.or(stop).or(strict_join)
                    } else {
                        strict_join
                    };
                    let join = if let Some(plan) = &mut self.plans.placement {
                        plan.branch_join(current, join, strict_join, stop)
                    } else {
                        join
                    };
                    let taken_body = self.region(taken, join, contexts, None)?;
                    let not_body = self.region(not_taken, join, contexts, None)?;
                    let both_transfer =
                        always_transfers(&taken_body) && always_transfers(&not_body);
                    nodes.push(Node::If {
                        condition: condition.clone(),
                        taken: taken_body,
                        not_taken: not_body,
                    });
                    if both_transfer {
                        return Ok(nodes);
                    }
                    if let Some(join) = join {
                        current = join;
                    } else {
                        return Ok(nodes);
                    }
                }
            }
        }
    }
}

fn always_transfers(nodes: &[Node]) -> bool {
    match nodes.last() {
        Some(
            Node::Break
            | Node::Continue
            | Node::BreakOuter { .. }
            | Node::ContinueOuter { .. }
            | Node::Return(_),
        ) => true,
        Some(Node::If {
            taken, not_taken, ..
        }) => always_transfers(taken) && always_transfers(not_taken),
        _ => false,
    }
}

fn enclose_tail(nodes: &mut [Node], nested_loops: usize) {
    for node in nodes {
        match node {
            Node::Break if nested_loops == 0 => *node = Node::BreakOuter { levels: 1 },
            Node::Continue if nested_loops == 0 => *node = Node::ContinueOuter { levels: 1 },
            Node::BreakOuter { levels } | Node::ContinueOuter { levels }
                if *levels >= nested_loops =>
            {
                *levels += 1;
            }
            Node::If {
                taken, not_taken, ..
            } => {
                enclose_tail(taken, nested_loops);
                enclose_tail(not_taken, nested_loops);
            }
            Node::Loop(body) => enclose_tail(body, nested_loops + 1),
            _ => {}
        }
    }
}

enum Signal {
    Normal,
    Break(usize),
    Continue(usize),
    Return(u64),
}

fn execute_nodes(nodes: &[Node], machine: &mut Machine) -> Result<Signal, Stop> {
    for node in nodes {
        let signal = match node {
            Node::Evaluate(value) => {
                value.evaluate(machine)?;
                Signal::Normal
            }
            Node::Step {
                address,
                assignments,
            } => {
                machine.step(*address, assignments)?;
                Signal::Normal
            }
            Node::If {
                condition,
                taken,
                not_taken,
            } => {
                let branch = if condition.evaluate(machine)? != 0 {
                    taken
                } else {
                    not_taken
                };
                execute_nodes(branch, machine)?
            }
            Node::Loop(body) => loop {
                match execute_nodes(body, machine)? {
                    Signal::Break(0) => break Signal::Normal,
                    Signal::Normal | Signal::Continue(0) => {}
                    Signal::Break(levels) => break Signal::Break(levels - 1),
                    Signal::Continue(levels) => break Signal::Continue(levels - 1),
                    Signal::Return(value) => break Signal::Return(value),
                }
            },
            Node::Break => Signal::Break(0),
            Node::Continue => Signal::Continue(0),
            Node::BreakOuter { levels } => Signal::Break(*levels),
            Node::ContinueOuter { levels } => Signal::Continue(*levels),
            Node::Return(value) => Signal::Return(value.evaluate(machine)?),
        };
        if !matches!(signal, Signal::Normal) {
            return Ok(signal);
        }
    }
    Ok(Signal::Normal)
}
