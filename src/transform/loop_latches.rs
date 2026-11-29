//! Share duplicated induction updates at loop latches. Syntax proposes; a
//! closed iteration and its whole-function frame decide acceptance.
use super::{loop_recovery::PreparedStorage, region_rewrite};
use crate::{
    codegen::goto_layout::GotoLayout,
    control_flow::{
        analysis::ControlFlowAnalysis,
        cfg::{BlockId, Target},
        postdom::{PostDomNode, PostDominators},
    },
    model::ir::{BinaryOp as B, Control, Expr, Place, Program, Reg},
    verification::{
        block_verify::region::{self, registers::Expanded},
        verify::{Solver, UnknownReason},
    },
};
use std::{
    collections::BTreeSet,
    time::{Duration, Instant},
};

pub const MODEL_ID: &str = "source-bound-loop-latch-sharing-v1";
pub const MAX_PROPOSALS: usize = 8;

#[cfg(test)]
mod tests;

#[derive(Clone, Debug)]
pub enum Error {
    Preparation(super::loop_recovery::Error),
    Rewrite(region_rewrite::Error),
    Region(region::Error),
    Source,
    Unknown(UnknownReason),
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "loop latch recovery: {self:?}")
    }
}
impl std::error::Error for Error {}

#[derive(Clone, Debug)]
pub struct Match {
    pub header: u64,
    pub canonical: u64,
    pub other: u64,
    pub join: u64,
    pub counter: Reg,
    pub delta: u64,
}
struct End {
    block: BlockId,
    counter: Reg,
    delta: u64,
    limit: Expr,
    feedback_equal: bool,
    canonical: bool,
}
fn increment(value: &Expr, counter: Reg) -> Option<u64> {
    let delta = match value {
        Expr::Binary(B::Add, a, b) => match (&**a, &**b) {
            (Expr::Register(r), Expr::Const(n)) | (Expr::Const(n), Expr::Register(r))
                if *r == counter =>
            {
                *n
            }
            _ => return None,
        },
        Expr::Binary(B::Sub, a, b) => match (&**a, &**b) {
            (Expr::Register(r), Expr::Const(n)) if *r == counter => n.wrapping_neg(),
            _ => return None,
        },
        _ => return None,
    };
    (delta != 0).then_some(delta)
}
fn pure_without(value: &Expr, counter: Reg) -> bool {
    let mut work = vec![value];
    while let Some(e) = work.pop() {
        match e {
            Expr::Load { .. } | Expr::CheckMemory { .. } => return false,
            Expr::Register(r) if *r == counter => return false,
            Expr::Unary(_, v) => work.push(v),
            Expr::Binary(_, a, b) => work.extend([&**a, &**b]),
            Expr::Select {
                condition,
                taken,
                not_taken,
            } => work.extend([&**condition, &**taken, &**not_taken]),
            _ => {}
        }
    }
    true
}
fn end(
    source: &Program,
    flat: &GotoLayout,
    header: BlockId,
    body: &BTreeSet<BlockId>,
    id: BlockId,
) -> Option<End> {
    if id == header {
        return None;
    }
    let block = source.cfg().block(id);
    let instructions = &source.instructions()[block.instructions.clone()];
    let last = instructions.last()?;
    let Control::Branch {
        condition: Expr::Binary(op @ (B::Eq | B::Ne), a, b),
        target,
    } = &last.control
    else {
        return None;
    };
    let taken = flat.resolve(source.cfg().block_at(*target)?);
    let fall = flat.resolve(
        source
            .cfg()
            .block_at(last.address.checked_add(u64::from(last.size))?)?,
    );
    let taken_header = taken == header;
    let outside = if taken_header {
        fall
    } else if fall == header {
        taken
    } else {
        return None;
    };
    if body.contains(&outside) {
        return None;
    }
    let assignments: Vec<_> = instructions.iter().flat_map(|i| &i.assignments).collect();
    let mut inspected = BTreeSet::new();
    for assignment in &assignments {
        let Place::Register(counter) = assignment.destination else {
            continue;
        };
        let Some(delta) = increment(&assignment.value, counter) else {
            continue;
        };
        let limit = if **a == Expr::Register(counter) {
            &**b
        } else if **b == Expr::Register(counter) {
            &**a
        } else {
            continue;
        };
        if !matches!(limit, Expr::Register(_) | Expr::Const(_)) || *limit == Expr::Register(counter)
        {
            continue;
        }
        let limit = limit.clone();
        if !inspected.insert(counter.0) {
            continue;
        }
        let mut increments = 0;
        let mut canonical = true;
        let valid = assignments.iter().all(|a| match a.destination {
            Place::Register(r) if r == counter => {
                if a.value == Expr::Register(counter) {
                    true
                } else if increment(&a.value, counter) == Some(delta) {
                    increments += 1;
                    true
                } else {
                    false
                }
            }
            Place::Register(r) => {
                canonical = false;
                limit != Expr::Register(r) && pure_without(&a.value, counter)
            }
            _ => false,
        });
        if valid && increments == 1 {
            return Some(End {
                block: id,
                counter,
                delta,
                limit,
                feedback_equal: taken_header ^ (*op == B::Ne),
                canonical,
            });
        }
    }
    None
}

/// Inspect a bounded dense source. At most eight syntax proposals are retained.
pub fn matches(source: &Program) -> Result<Vec<Match>, Error> {
    if source.register_count() > region::MAX_REGISTERS - 4 {
        return Ok(vec![]);
    }
    region::registers::compact(source).map_err(Error::Region)?;
    let Some(flat) = GotoLayout::compute(source) else {
        return Ok(vec![]);
    };
    let Ok(analysis) = ControlFlowAnalysis::compute(source.cfg()) else {
        return Ok(vec![]);
    };
    let Ok(postdom) = PostDominators::compute(source.cfg()) else {
        return Ok(vec![]);
    };
    let mut result = Vec::new();
    for natural in analysis.natural_loops() {
        if flat.resolve(natural.header) != natural.header {
            continue;
        }
        let ends: Vec<_> = natural
            .body
            .iter()
            .filter_map(|&id| end(source, &flat, natural.header, &natural.body, id))
            .collect();
        let mut exits = BTreeSet::new();
        for &id in &natural.body {
            for edge in &source.cfg().block(id).successors {
                if let Target::Block(to) = edge.target
                    && !natural.body.contains(&to)
                {
                    exits.insert(to);
                }
            }
        }
        let Some(PostDomNode::Block(mut join)) =
            postdom.nearest_common_post_dominator(&exits.into_iter().collect::<Vec<_>>())
        else {
            continue;
        };
        let mut joins = Vec::new();
        for _ in 0..3 {
            if !natural.body.contains(&join) {
                joins.push(join);
            }
            let Some(PostDomNode::Block(next)) = postdom.immediate_post_dominator(join) else {
                break;
            };
            if next == join {
                break;
            }
            join = next;
        }
        for a in ends.iter().filter(|e| e.canonical) {
            for b in &ends {
                if a.block == b.block
                    || a.counter != b.counter
                    || a.delta != b.delta
                    || a.limit != b.limit
                    || a.feedback_equal != b.feedback_equal
                {
                    continue;
                }
                for &join in &joins {
                    result.push(Match {
                        header: source.cfg().block(natural.header).start,
                        canonical: source.cfg().block(a.block).start,
                        other: source.cfg().block(b.block).start,
                        join: source.cfg().block(join).start,
                        counter: a.counter,
                        delta: a.delta,
                    });
                    if result.len() == MAX_PROPOSALS {
                        return Ok(result);
                    }
                }
            }
        }
    }
    Ok(result)
}

pub fn propose(
    source: &Program,
    found: &Match,
) -> Result<(region_rewrite::Proposal, Vec<u64>), Error> {
    // Rebind caller-supplied match metadata to actual, freshly checked syntax.
    let rebound = matches(source)?.into_iter().any(|m| {
        m.header == found.header
            && m.canonical == found.canonical
            && m.other == found.other
            && m.join == found.join
            && m.counter == found.counter
            && m.delta == found.delta
    });
    if !rebound {
        return Err(Error::Source);
    }
    let other = source.cfg().block_at(found.other).ok_or(Error::Source)?;
    let range = source.cfg().block(other).instructions.clone();
    let mut rows = source.instructions().to_vec();
    for i in &mut rows[range.clone()] {
        i.assignments
            .retain(|a| !matches!(a.destination, Place::Register(r) if r == found.counter));
    }
    rows[range.end - 1].control = Control::Jump(found.canonical);
    let candidate = Program::new(
        source.cfg().block(source.cfg().entry()).start,
        source.register_count(),
        rows,
    )
    .map_err(|_| Error::Source)?;
    let proposal = region_rewrite::Proposal::new(
        source,
        &candidate,
        found.header,
        &[found.header, found.join],
    )
    .map_err(Error::Rewrite)?;
    let mut affected = BTreeSet::new();
    let mut pending = vec![
        source
            .cfg()
            .block_at(found.canonical)
            .ok_or(Error::Source)?,
        other,
    ];
    while let Some(id) = pending.pop() {
        let block = source.cfg().block(id);
        if block.start == found.header || block.start == found.join || !affected.insert(id) {
            continue;
        }
        for edge in &block.successors {
            if let Target::Block(to) = edge.target {
                pending.push(to);
            }
        }
    }
    let cuts = source
        .cfg()
        .blocks()
        .iter()
        .filter(|b| {
            !affected.contains(&b.id)
                && proposal.before().source_to_region().contains_key(&b.start)
                && proposal.after().source_to_region().contains_key(&b.start)
        })
        .take(region::composition::MAX_CUTS - 1)
        .map(|b| b.start)
        .collect();
    Ok((proposal, cuts))
}

#[derive(Clone, Debug)]
pub struct Recovered {
    prepared: PreparedStorage,
    verified: region_rewrite::Verified,
    expanded: Expanded,
    found: Match,
}
fn same(a: &Program, b: &Program) -> bool {
    a.register_count() == b.register_count()
        && a.cfg().block(a.cfg().entry()).start == b.cfg().block(b.cfg().entry()).start
        && a.instructions() == b.instructions()
}
impl Recovered {
    pub fn source(&self) -> &Program {
        self.prepared.source()
    }
    pub fn program(&self) -> &Program {
        self.expanded.program()
    }
    pub fn parameters(&self) -> &[Reg] {
        self.prepared.parameters()
    }
    pub fn prepared(&self) -> &PreparedStorage {
        &self.prepared
    }
    pub fn verified(&self) -> &region_rewrite::Verified {
        &self.verified
    }
    pub fn matched(&self) -> &Match {
        &self.found
    }
    pub fn extend_input(&self, input: &[u64], fresh: u64) -> Result<Vec<u64>, Error> {
        let input = self
            .prepared
            .storage()
            .extend_input(input, fresh)
            .map_err(|e| Error::Preparation(super::loop_recovery::Error::Storage(e)))?;
        self.expanded
            .extend_input(&input, fresh)
            .map_err(Error::Region)
    }
    pub fn validate(&self) -> Result<(), Error> {
        self.prepared.validate().map_err(Error::Preparation)?;
        self.verified.validate().map_err(Error::Rewrite)?;
        self.expanded.validate().map_err(Error::Region)?;
        let compact = self.prepared.compact();
        if !same(self.verified.source(), compact.program())
            || !same(self.verified.program(), self.expanded.source())
            || self.expanded.registers() != compact.registers()
        {
            return Err(Error::Source);
        }
        Ok(())
    }
}
pub fn recover(
    source: &Program,
    parameters: &[Reg],
    solver: &Solver,
) -> Result<Option<Recovered>, Error> {
    recover_with_deadline(
        source,
        parameters,
        solver,
        Instant::now() + Duration::from_secs(15),
    )
}
pub fn recover_with_deadline(
    source: &Program,
    parameters: &[Reg],
    solver: &Solver,
    deadline: Instant,
) -> Result<Option<Recovered>, Error> {
    if Instant::now() >= deadline {
        return Err(Error::Unknown(UnknownReason::SolverTimeout));
    }
    let prepared = PreparedStorage::new(source, parameters).map_err(Error::Preparation)?;
    let recipes = matches(prepared.compact().program())?;
    let mut failure = None;
    for found in recipes {
        if Instant::now() >= deadline {
            return Err(Error::Unknown(UnknownReason::SolverTimeout));
        }
        let result = propose(prepared.compact().program(), &found).and_then(|(proposal, cuts)| {
            proposal
                .verify(&cuts, solver, deadline)
                .map_err(Error::Rewrite)
        });
        match result {
            Ok(verified) => {
                let expanded = prepared
                    .compact()
                    .expand_candidate(verified.program())
                    .map_err(Error::Region)?;
                let result = Recovered {
                    prepared,
                    verified,
                    expanded,
                    found,
                };
                result.validate()?;
                return Ok(Some(result));
            }
            Err(error) => failure = Some(error),
        }
    }
    failure.map_or(Ok(None), Err)
}
