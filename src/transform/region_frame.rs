//! Exact outside context and continuation interface for a region replacement.
use crate::model::ir::{Control, Program};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    Source,
    Boundary,
    Frame,
    Entry,
    Continuation,
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "rolled-loop function context: {self:?}")
    }
}
impl std::error::Error for Error {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Evidence {
    pub original_region_instructions: usize,
    pub candidate_region_instructions: usize,
    pub outside_instructions: usize,
    pub excluded_continuation_reads_checked: usize,
}

fn successors(source: &Program) -> Result<BTreeMap<u64, Vec<u64>>, Error> {
    let known: BTreeSet<_> = source.instructions().iter().map(|i| i.address).collect();
    let mut result = BTreeMap::new();
    for i in source.instructions() {
        let fall = i
            .address
            .checked_add(u64::from(i.size))
            .ok_or(Error::Boundary)?;
        let next = match i.control {
            Control::Next => vec![fall],
            Control::Jump(pc) => vec![pc],
            Control::Branch { target, .. } => vec![target, fall],
            Control::Return(_) => vec![],
        };
        if next.iter().any(|pc| !known.contains(pc)) {
            return Err(Error::Boundary);
        }
        result.insert(i.address, next);
    }
    Ok(result)
}
fn reachable(edges: &BTreeMap<u64, Vec<u64>>, entry: u64, stops: &BTreeSet<u64>) -> BTreeSet<u64> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![entry];
    while let Some(pc) = todo.pop() {
        if seen.insert(pc) {
            todo.extend(edges[&pc].iter().filter(|pc| !stops.contains(pc)).copied());
        }
    }
    seen
}
pub(crate) fn validate(
    source: &Program,
    candidate: &Program,
    before: &crate::verification::block_verify::region::extraction::Region,
    outputs: &crate::verification::block_verify::region::extraction::live_out::ContinuationOutputs,
) -> Result<Evidence, Error> {
    if !outputs.matches(before) {
        return Err(Error::Source);
    }
    outputs.validate().map_err(|_| Error::Continuation)?;
    if !before.belongs_to(source) || source.register_count() != candidate.register_count() {
        return Err(Error::Source);
    }
    before.validate().map_err(|_| Error::Source)?;
    let entry = source.cfg().block(source.cfg().entry()).start;
    if entry != candidate.cfg().block(candidate.cfg().entry()).start {
        return Err(Error::Boundary);
    }
    let header = before.source_entry();
    let stops: BTreeSet<_> = before.continuations().iter().copied().collect();
    let a = successors(source)?;
    let b = successors(candidate)?;
    let original: BTreeSet<_> = before.source_to_region().keys().copied().collect();
    let replacement = reachable(&b, header, &stops);
    let ra = reachable(&a, entry, &BTreeSet::new());
    let rb = reachable(&b, entry, &BTreeSet::new());
    for (edges, body, all) in [(&a, &original, &ra), (&b, &replacement, &rb)] {
        if body.contains(&entry) && entry != header {
            return Err(Error::Entry);
        }
        for pc in all.difference(body) {
            if edges[pc]
                .iter()
                .any(|next| body.contains(next) && *next != header)
            {
                return Err(Error::Entry);
            }
        }
    }
    let oa: BTreeSet<_> = ra.difference(&original).copied().collect();
    let ob: BTreeSet<_> = rb.difference(&replacement).copied().collect();
    if oa != ob {
        return Err(Error::Frame);
    }
    let source_rows: BTreeMap<_, _> = source
        .instructions()
        .iter()
        .map(|i| (i.address, i))
        .collect();
    let candidate_rows: BTreeMap<_, _> = candidate
        .instructions()
        .iter()
        .map(|i| (i.address, i))
        .collect();
    for pc in &oa {
        if source_rows.get(pc) != candidate_rows.get(pc) {
            return Err(Error::Frame);
        }
    }
    if replacement
        .iter()
        .any(|pc| matches!(candidate_rows[pc].control, Control::Return(_)))
    {
        return Err(Error::Boundary);
    }
    let excluded = outputs
        .check_candidate_continuations(before, candidate)
        .map_err(|_| Error::Continuation)?;
    Ok(Evidence {
        original_region_instructions: original.len(),
        candidate_region_instructions: replacement.len(),
        outside_instructions: oa.len(),
        excluded_continuation_reads_checked: excluded,
    })
}
