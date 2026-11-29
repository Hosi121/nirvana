use super::*;
use crate::model::ir::{Assignment, Expr};
use crate::verification::verify::Solver;
use extraction::{
    live_out,
    repeat::{self, Prefixed},
};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct VerificationProblem {
    proposal: Proposal,
    prefixed: Prefixed,
    outputs: live_out::ContinuationOutputs,
    query: region::Query,
    completion: region::Query,
    composition: region::composition::Problem,
}
#[derive(Clone, Debug)]
pub struct Verified {
    problem: VerificationProblem,
    complete: repeat::Complete,
    proof: Box<region::composition::Certificate>,
    frame: FrameEvidence,
}
impl Proposal {
    pub fn verification_problem(&self) -> Result<VerificationProblem, Error> {
        if self.padded.register_count() != self.source.register_count() + 2
            || self.padded.instructions() != self.source.instructions()
            || !self.before.belongs_to(&self.padded)
            || self.program.register_count() != self.padded.register_count()
            || self.entries.len() != self.offsets.len()
            || !(MIN_LANES..=MAX_LANES).contains(&self.entries.len())
            || self.counter != Reg(self.source.register_count() + 1)
        {
            return Err(Error::Source);
        }
        let stops = [self.exit, self.feedback];
        let prefix = extraction::extract(&self.program, self.entries[0], &stops, None)?;
        let iteration = extraction::extract(&self.program, self.feedback, &stops, None)?;
        let unfolded = repeat::unfold(&iteration, self.rounds())?;
        let prefixed = Prefixed::new(&prefix, &unfolded)?;
        let completion = prefixed.completion_query()?;
        let outputs = live_out::derive(&self.before)?;
        let shared: Vec<_> = (0..self.padded.register_count()).map(Reg).collect();
        let query = region::query_at_returns(
            self.before.program(),
            prefixed.program(),
            &shared,
            outputs.returns(),
        )?;
        let mut cuts = vec![region::composition::Cut {
            before: self
                .before
                .program()
                .cfg()
                .block(self.before.program().cfg().entry())
                .start,
            after: prefixed
                .program()
                .cfg()
                .block(prefixed.program().cfg().entry())
                .start,
            shared,
            before_invariants: vec![],
            after_invariants: vec![],
        }];
        let mut shared: Vec<_> = (0..self.source.register_count()).map(Reg).collect();
        // The extracted return capture is part of every normal interface,
        // including continuation tags that do not return from the function.
        shared.push(self.before.return_register());
        for ((&entry, &offset), after) in self
            .entries
            .iter()
            .zip(&self.offsets)
            .zip(prefixed.round_entries())
        {
            cuts.push(region::composition::Cut {
                before: *self
                    .before
                    .source_to_region()
                    .get(&entry)
                    .ok_or(Error::Projection)?,
                after,
                shared: shared.clone(),
                before_invariants: vec![],
                after_invariants: vec![Assignment {
                    destination: self.counter.into(),
                    value: Expr::Const(offset),
                }],
            });
        }
        let composition =
            region::composition::Problem::new(&query, &cuts).map_err(|_| Error::Projection)?;
        Ok(VerificationProblem {
            proposal: self.clone(),
            prefixed,
            outputs,
            query,
            completion,
            composition,
        })
    }
    pub fn verify(&self, solver: &Solver) -> Result<Verified, Error> {
        self.verify_until(solver, Instant::now() + Duration::from_secs(15))
    }
    pub(crate) fn verify_until(
        &self,
        solver: &Solver,
        deadline: Instant,
    ) -> Result<Verified, Error> {
        if Instant::now() >= deadline {
            return Err(Error::Unknown(UnknownReason::SolverTimeout));
        }
        self.verification_problem()?.check_until(solver, deadline)
    }
}
impl VerificationProblem {
    pub fn proposal(&self) -> &Proposal {
        &self.proposal
    }
    pub fn query(&self) -> &region::Query {
        &self.query
    }
    pub fn completion_query(&self) -> &region::Query {
        &self.completion
    }
    pub fn composition(&self) -> &region::composition::Problem {
        &self.composition
    }
    pub fn check(&self, solver: &Solver) -> Result<Verified, Error> {
        self.check_until(solver, Instant::now() + Duration::from_secs(15))
    }
    fn check_until(&self, solver: &Solver, deadline: Instant) -> Result<Verified, Error> {
        let complete = match self.prefixed.check_complete_until(
            &solver.limited_to(Duration::from_secs(5)),
            deadline.min(Instant::now() + Duration::from_secs(5)),
        ) {
            repeat::Completion::Complete(c) => c,
            repeat::Completion::BoundExceeded(w) => return Err(Error::Incomplete(w)),
            repeat::Completion::Unknown(reason) => return Err(Error::Unknown(reason)),
        };
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(Error::Unknown(UnknownReason::SolverTimeout));
        }
        let proof = match self.composition.check(solver, remaining) {
            region::composition::Outcome::Verified(c) => c,
            region::composition::Outcome::Unproved(f) => return Err(Error::Unproved(f)),
        };
        let frame = super::super::region_frame::validate(
            &self.proposal.padded,
            &self.proposal.program,
            &self.proposal.before,
            &self.outputs,
        )
        .map_err(Error::Frame)?;
        let result = Verified {
            problem: self.clone(),
            complete,
            proof,
            frame,
        };
        result.validate()?;
        Ok(result)
    }
}
impl Verified {
    pub fn proposal(&self) -> &Proposal {
        &self.problem.proposal
    }
    pub fn source(&self) -> &Program {
        self.proposal().source()
    }
    pub fn program(&self) -> &Program {
        self.proposal().program()
    }
    pub fn query(&self) -> &region::Query {
        &self.problem.query
    }
    pub fn completion_query(&self) -> &region::Query {
        &self.problem.completion
    }
    pub fn proof(&self) -> &region::composition::Certificate {
        &self.proof
    }
    pub fn frame(&self) -> &FrameEvidence {
        &self.frame
    }
    pub fn validate(&self) -> Result<(), Error> {
        let p = self.proposal();
        p.before.validate()?;
        self.problem.prefixed.validate()?;
        if !p.before.belongs_to(&p.padded)
            || !self.complete.source_region().belongs_to(&p.program)
            || self.complete.rounds() != p.rounds()
            || !self.proof.matches(self.query())
            || self.complete.program().instructions()
                != self.problem.prefixed.program().instructions()
        {
            return Err(Error::Source);
        }
        let frame = super::super::region_frame::validate(
            &p.padded,
            &p.program,
            &p.before,
            &self.problem.outputs,
        )
        .map_err(Error::Frame)?;
        if frame != self.frame {
            return Err(Error::Source);
        }
        Ok(())
    }
}
