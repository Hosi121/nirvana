use super::*;
use crate::transform::{guarded_regions, loop_latches};

/// Distinct proof producers share the source/ABI interface used by C selection.
#[derive(Clone, Debug)]
pub enum Recovery {
    Lanes(Box<Recovered>),
    Guarded(Box<guarded_regions::Recovered>),
    Latches(Box<loop_latches::Recovered>),
}
#[derive(Clone, Debug)]
pub enum RecoveryError {
    Lanes(loop_recovery::Error),
    Guarded(guarded_regions::Error),
    Latches(loop_latches::Error),
}
impl std::fmt::Display for RecoveryError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Lanes(e) => e.fmt(f),
            Self::Guarded(e) => e.fmt(f),
            Self::Latches(e) => e.fmt(f),
        }
    }
}
impl std::error::Error for RecoveryError {}
impl Recovery {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Lanes(_) => "load_update_store",
            Self::Guarded(_) => "guarded_regions",
            Self::Latches(_) => "loop_latches",
        }
    }
    pub fn source(&self) -> &Program {
        match self {
            Self::Lanes(r) => r.source(),
            Self::Guarded(r) => r.source(),
            Self::Latches(r) => r.source(),
        }
    }
    pub fn program(&self) -> &Program {
        match self {
            Self::Lanes(r) => r.program(),
            Self::Guarded(r) => r.program(),
            Self::Latches(r) => r.program(),
        }
    }
    pub fn parameters(&self) -> &[crate::model::ir::Reg] {
        match self {
            Self::Lanes(r) => r.parameters(),
            Self::Guarded(r) => r.parameters(),
            Self::Latches(r) => r.parameters(),
        }
    }
    pub fn prepared(&self) -> &loop_recovery::PreparedStorage {
        match self {
            Self::Lanes(r) => r.prepared(),
            Self::Guarded(r) => r.prepared(),
            Self::Latches(r) => r.prepared(),
        }
    }
    pub fn lane_recovery(&self) -> Option<&Recovered> {
        match self {
            Self::Lanes(r) => Some(r),
            _ => None,
        }
    }
    pub fn guarded_recovery(&self) -> Option<&guarded_regions::Recovered> {
        match self {
            Self::Guarded(r) => Some(r),
            _ => None,
        }
    }
    pub fn latch_recovery(&self) -> Option<&loop_latches::Recovered> {
        match self {
            Self::Latches(r) => Some(r),
            _ => None,
        }
    }
    pub fn extend_input(&self, input: &[u64], fresh: u64) -> Result<Vec<u64>, RecoveryError> {
        match self {
            Self::Lanes(r) => r.extend_input(input, fresh).map_err(RecoveryError::Lanes),
            Self::Guarded(r) => r.extend_input(input, fresh).map_err(RecoveryError::Guarded),
            Self::Latches(r) => r.extend_input(input, fresh).map_err(RecoveryError::Latches),
        }
    }
    pub fn validate(&self) -> Result<(), RecoveryError> {
        match self {
            Self::Lanes(r) => r.validate().map_err(RecoveryError::Lanes),
            Self::Guarded(r) => r.validate().map_err(RecoveryError::Guarded),
            Self::Latches(r) => r.validate().map_err(RecoveryError::Latches),
        }
    }
}

/// The selected text and its immutable, source-bound proof chain.
#[derive(Clone, Debug)]
pub struct Candidate {
    pub(super) output: ReadableC,
    pub(super) recovery: Recovery,
}
impl Candidate {
    pub fn output(&self) -> &ReadableC {
        &self.output
    }
    pub fn recovery(&self) -> &Recovery {
        &self.recovery
    }
}
