//! Restore a proved dense region to its checked storage and original ABI IDs.
use super::*;
use crate::transform::loop_recovery::PreparedStorage;
use crate::verification::{block_verify::region::registers::Expanded, verify::Solver};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct Recovered {
    prepared: PreparedStorage,
    verified: Verified,
    expanded: Expanded,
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
    pub fn verified(&self) -> &Verified {
        &self.verified
    }
    pub fn expansion(&self) -> &Expanded {
        &self.expanded
    }
    pub fn extend_input(&self, input: &[u64], fresh: u64) -> Result<Vec<u64>, Error> {
        let input = self
            .prepared
            .storage()
            .extend_input(input, fresh)
            .map_err(|e| Error::Preparation(crate::transform::loop_recovery::Error::Storage(e)))?;
        self.expanded
            .extend_input(&input, fresh)
            .map_err(Error::Region)
    }
    pub fn validate(&self) -> Result<(), Error> {
        self.prepared.validate().map_err(Error::Preparation)?;
        self.verified.validate()?;
        self.expanded.validate()?;
        let compact = self.prepared.compact();
        let base = compact.registers().len();
        if !same(self.verified.source(), compact.program())
            || !same(self.verified.program(), self.expanded.source())
            || self.expanded.registers().get(..base) != Some(compact.registers())
            || self.expanded.registers()[base..]
                .iter()
                .enumerate()
                .any(|(n, r)| r.0 != self.prepared.storage().program().register_count() + n)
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
    let Some(proposal) = propose(prepared.compact().program())? else {
        return Ok(None);
    };
    let verified = proposal.verify_until(solver, deadline)?;
    let expanded = prepared.compact().expand_candidate(verified.program())?;
    let result = Recovered {
        prepared,
        verified,
        expanded,
    };
    result.validate()?;
    Ok(Some(result))
}
