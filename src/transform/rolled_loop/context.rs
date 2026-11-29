//! Apply a sealed region rewrite inside an unchanged function context.
use super::*;

pub const CONTEXT_MODEL_ID: &str = "checked-rolled-function-context-v1";

pub use super::super::region_frame::{Error as ContextError, Evidence as ContextEvidence};

/// Whole-function return/RAM/first-fault correspondence. Original machine-step
/// snapshots and instruction budgets keep their separate executable contracts.
#[derive(Clone, Debug)]
pub struct ContextualRoll {
    verified: Box<VerifiedRoll>,
    evidence: ContextEvidence,
}
impl ContextualRoll {
    pub fn program(&self) -> &Program {
        self.verified.program()
    }
    pub fn source(&self) -> &Program {
        self.verified.proposal().source()
    }
    pub fn verified_region(&self) -> &VerifiedRoll {
        &self.verified
    }
    pub fn evidence(&self) -> &ContextEvidence {
        &self.evidence
    }
    pub fn validate(&self) -> Result<(), ContextError> {
        check(&self.verified).map(|_| ())
    }
}
impl VerifiedRoll {
    /// Frame and entry checks connect the sealed region to its original whole
    /// function. The continuation interface covers both programs' future reads.
    pub fn in_context(&self) -> Result<ContextualRoll, ContextError> {
        let evidence = check(self)?;
        Ok(ContextualRoll {
            verified: Box::new(self.clone()),
            evidence,
        })
    }
}

fn check(verified: &VerifiedRoll) -> Result<ContextEvidence, ContextError> {
    let proposal = verified.proposal();
    if !verified.outputs().matches(proposal.source_region())
        || !verified
            .complete()
            .source_region()
            .belongs_to(proposal.program())
    {
        return Err(ContextError::Source);
    }
    verified
        .outputs()
        .validate()
        .map_err(|_| ContextError::Continuation)?;
    frame_with_outputs(proposal, verified.outputs())
}

#[cfg(test)]
pub(super) fn frame(proposal: &Proposal) -> Result<ContextEvidence, ContextError> {
    let outputs = extraction::live_out::derive(proposal.source_region())
        .map_err(|_| ContextError::Continuation)?;
    frame_with_outputs(proposal, &outputs)
}

fn frame_with_outputs(
    proposal: &Proposal,
    outputs: &extraction::live_out::ContinuationOutputs,
) -> Result<ContextEvidence, ContextError> {
    super::super::region_frame::validate(
        &proposal.padded,
        proposal.program(),
        proposal.source_region(),
        outputs,
    )
}
