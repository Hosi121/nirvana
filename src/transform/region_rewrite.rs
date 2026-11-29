//! A checked replacement of one closed DAG, including an existing loop's
//! single iteration. Entry/continuation interfaces retain the whole-function
//! context; no cycle is admitted inside either extracted region.
use crate::model::ir::{Program, Reg};
use crate::verification::{
    block_verify::region::{self, composition, extraction},
    verify::{Solver, UnknownReason},
};
use std::time::{Duration, Instant};

pub use super::region_frame::{Error as FrameError, Evidence as FrameEvidence};
pub const MODEL_ID: &str = "source-bound-dag-replacement-v1";
pub const CONTEXT_MODEL_ID: &str = "checked-region-function-context-v1";

#[derive(Clone, Debug)]
pub enum Error {
    Limit,
    Source,
    Region(region::Error),
    Extraction(extraction::ExtractionError),
    Composition(composition::BuildError),
    Frame(FrameError),
    Unknown(UnknownReason),
    Unproved(Box<composition::Failure>),
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "DAG replacement: {self:?}")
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
    program: Program,
    before: extraction::Region,
    after: extraction::Region,
    outputs: extraction::live_out::ContinuationOutputs,
    query: region::Query,
    frame: FrameEvidence,
}
impl Proposal {
    /// The source is a bounded dense namespace. Input programs are checked
    /// before recursive cloning; the frame is checked before asking a solver.
    pub fn new(
        source: &Program,
        program: &Program,
        entry: u64,
        stops: &[u64],
    ) -> Result<Self, Error> {
        if source.register_count() > region::MAX_REGISTERS - 4
            || source.register_count() != program.register_count()
        {
            return Err(Error::Limit);
        }
        region::registers::compact(source)?;
        region::registers::compact(program)?;
        let before = extraction::extract(source, entry, stops, None)?;
        let after = extraction::extract(program, entry, stops, None)?;
        if before.continuations() != after.continuations() {
            return Err(Error::Source);
        }
        let outputs = extraction::live_out::derive(&before)?;
        let frame = super::region_frame::validate(source, program, &before, &outputs)
            .map_err(Error::Frame)?;
        let shared: Vec<_> = (0..before.program().register_count()).map(Reg).collect();
        let query = region::query_at_returns(
            before.program(),
            after.program(),
            &shared,
            outputs.returns(),
        )?;
        Ok(Self {
            source: source.clone(),
            program: program.clone(),
            before,
            after,
            outputs,
            query,
            frame,
        })
    }
    pub fn source(&self) -> &Program {
        &self.source
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn before(&self) -> &extraction::Region {
        &self.before
    }
    pub fn after(&self) -> &extraction::Region {
        &self.after
    }
    pub fn query(&self) -> &region::Query {
        &self.query
    }
    pub fn frame(&self) -> &FrameEvidence {
        &self.frame
    }

    /// Cuts are source PCs common to both extractions. The initial synthetic
    /// entry is always separate; the return capture is shared at every cut.
    pub fn problem(&self, source_cuts: &[u64]) -> Result<composition::Problem, Error> {
        if source_cuts.len() >= composition::MAX_CUTS {
            return Err(Error::Limit);
        }
        let shared: Vec<_> = (0..self.before.program().register_count())
            .map(Reg)
            .collect();
        let mut cuts = vec![composition::Cut {
            before: self
                .before
                .program()
                .cfg()
                .block(self.before.program().cfg().entry())
                .start,
            after: self
                .after
                .program()
                .cfg()
                .block(self.after.program().cfg().entry())
                .start,
            shared: shared.clone(),
            before_invariants: vec![],
            after_invariants: vec![],
        }];
        for pc in source_cuts {
            let (Some(&before), Some(&after)) = (
                self.before.source_to_region().get(pc),
                self.after.source_to_region().get(pc),
            ) else {
                return Err(Error::Source);
            };
            if cuts.iter().any(|c| c.before == before || c.after == after) {
                continue;
            }
            cuts.push(composition::Cut {
                before,
                after,
                shared: shared.clone(),
                before_invariants: vec![],
                after_invariants: vec![],
            });
        }
        composition::Problem::new(&self.query, &cuts).map_err(Error::Composition)
    }
    pub fn verify(
        &self,
        source_cuts: &[u64],
        solver: &Solver,
        deadline: Instant,
    ) -> Result<Verified, Error> {
        if Instant::now() >= deadline {
            return Err(Error::Unknown(UnknownReason::SolverTimeout));
        }
        let problem = self.problem(source_cuts)?;
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(Error::Unknown(UnknownReason::SolverTimeout));
        }
        let proof = match problem.check(solver, remaining.min(Duration::from_secs(15))) {
            composition::Outcome::Verified(proof) => proof,
            composition::Outcome::Unproved(failure) => return Err(Error::Unproved(failure)),
        };
        let result = Verified {
            proposal: self.clone(),
            proof,
        };
        result.validate()?;
        Ok(result)
    }
}

#[derive(Clone, Debug)]
pub struct Verified {
    proposal: Proposal,
    proof: Box<composition::Certificate>,
}
impl Verified {
    pub fn proposal(&self) -> &Proposal {
        &self.proposal
    }
    pub fn source(&self) -> &Program {
        self.proposal.source()
    }
    pub fn program(&self) -> &Program {
        self.proposal.program()
    }
    pub fn query(&self) -> &region::Query {
        self.proposal.query()
    }
    pub fn proof(&self) -> &composition::Certificate {
        &self.proof
    }
    pub fn frame(&self) -> &FrameEvidence {
        self.proposal.frame()
    }
    pub fn validate(&self) -> Result<(), Error> {
        let p = &self.proposal;
        p.before.validate()?;
        p.after.validate()?;
        if !p.before.belongs_to(&p.source)
            || !p.after.belongs_to(&p.program)
            || !self.proof.matches(&p.query)
        {
            return Err(Error::Source);
        }
        let frame = super::region_frame::validate(&p.source, &p.program, &p.before, &p.outputs)
            .map_err(Error::Frame)?;
        if frame != p.frame {
            return Err(Error::Source);
        }
        Ok(())
    }
}
