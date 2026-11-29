//! Roll repeated guarded regions, retaining the untouched source for acceptance.
//! Matching proposes only a template. Completed unfolding, cut correspondence
//! and the whole-function frame certify return, all RAM and the first fault.
use crate::model::ir::{Program, Reg};
use crate::verification::block_verify::region::{self, extraction};
use crate::verification::verify::UnknownReason;

mod mapped;
mod parameters;
mod propose;
mod verify;
pub use super::region_frame::{Error as FrameError, Evidence as FrameEvidence};
pub use mapped::{Recovered, recover, recover_with_deadline};
pub use verify::{VerificationProblem, Verified};

pub const MODEL_ID: &str = "source-bound-guarded-region-roll-v1";
pub const CONTEXT_MODEL_ID: &str = "checked-region-function-context-v1";
pub const MAX_LANES: usize = 8;
pub const MIN_LANES: usize = 4;

#[derive(Clone, Debug)]
pub enum Error {
    Limit,
    Source,
    Projection,
    Region(region::Error),
    Extraction(extraction::ExtractionError),
    Unknown(UnknownReason),
    Incomplete(Box<extraction::repeat::Exhaustion>),
    Unproved(Box<region::composition::Failure>),
    Frame(FrameError),
    Preparation(super::loop_recovery::Error),
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "guarded-region recovery: {self:?}")
    }
}
impl std::error::Error for Error {}
impl From<region::Error> for Error {
    fn from(e: region::Error) -> Self {
        Self::Region(e)
    }
}
impl From<extraction::ExtractionError> for Error {
    fn from(e: extraction::ExtractionError) -> Self {
        Self::Extraction(e)
    }
}

#[derive(Clone, Debug)]
pub struct Proposal {
    source: Program,
    padded: Program,
    program: Program,
    before: extraction::Region,
    entries: Vec<u64>,
    offsets: Vec<u64>,
    exit: u64,
    counter: Reg,
    feedback: u64,
}
impl Proposal {
    pub fn source(&self) -> &Program {
        &self.source
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn source_region(&self) -> &extraction::Region {
        &self.before
    }
    pub fn entries(&self) -> &[u64] {
        &self.entries
    }
    pub fn offsets(&self) -> &[u64] {
        &self.offsets
    }
    pub fn counter(&self) -> Reg {
        self.counter
    }
    pub fn rounds(&self) -> usize {
        self.entries.len() + 1
    }
}

/// Match a bounded dense storage IR. Original source instructions and PC labels
/// stay intact; block aggregation is confined to disposable proposal templates.
pub fn propose(source: &Program) -> Result<Option<Proposal>, Error> {
    if source.register_count() > region::MAX_REGISTERS - 6 {
        return Err(Error::Limit);
    }
    // Shared preflight bounds every source expression, including unreachable
    // blocks, before recursive equality checks and clones in template inference.
    region::registers::compact(source)?;
    Ok(propose::build(source))
}

#[cfg(test)]
mod tests;
