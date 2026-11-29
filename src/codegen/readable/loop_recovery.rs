//! Opt-in loop recovery with the original render retained as its reference.
//!
//! Region completion, local equivalence, function context and storage naming
//! are checked before rendering. C emission remains a separate M0 boundary.
use super::{ReadableC, ReadableError, ReadableOptions, SignedStorageProvenance};
use crate::model::{ir::Program, middle_ir::Function};
use crate::transform::loop_recovery::{self, EntryAttempt, Recovered};
use crate::verification::verify::Solver;
use std::time::{Duration, Instant};

pub const MODEL_ID: &str = "checked-readable-loop-selection-v1";

#[derive(Clone, Debug)]
pub enum Retention {
    Provenance(&'static str),
    Recovery(loop_recovery::Reason),
    Guarded(crate::transform::guarded_regions::Error),
    Latches(crate::transform::loop_latches::Error),
    Rendering(ReadableError),
    Parameters,
    Quality,
}
impl Retention {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Provenance(_) => "provenance_unavailable",
            Self::Recovery(loop_recovery::Reason::Unknown(_)) => "unknown",
            Self::Guarded(crate::transform::guarded_regions::Error::Unknown(_)) => "unknown",
            Self::Guarded(crate::transform::guarded_regions::Error::Incomplete(_)) => "incomplete",
            Self::Guarded(_) => "recovery_unavailable",
            Self::Latches(error) if latch_unknown(error) => "unknown",
            Self::Latches(_) => "recovery_unavailable",
            Self::Recovery(loop_recovery::Reason::Counterexample(_)) => "counterexample",
            Self::Recovery(loop_recovery::Reason::Incomplete(_)) => "incomplete",
            Self::Recovery(loop_recovery::Reason::NoGroups) => "no_groups",
            Self::Recovery(_) => "recovery_unavailable",
            Self::Rendering(_) => "rendering_unavailable",
            Self::Parameters => "parameters",
            Self::Quality => "quality",
        }
    }
}

mod candidate;
pub use candidate::{Candidate, Recovery, RecoveryError};

fn latch_unknown(error: &crate::transform::loop_latches::Error) -> bool {
    use crate::transform::{loop_latches::Error as L, region_rewrite::Error as R};
    use crate::verification::block_verify::region::Verdict;
    match error {
        L::Unknown(_) | L::Rewrite(R::Unknown(_)) => true,
        L::Rewrite(R::Unproved(failure)) => matches!(failure.verdict, Verdict::Unknown(_)),
        _ => false,
    }
}

/// Keeps baseline stage evidence separate from the selected C's evidence.
/// A quality-declined candidate can still be inspected without being adopted.
#[derive(Clone, Debug)]
pub struct Emission {
    baseline: ReadableC,
    candidate: Option<Candidate>,
    retention: Option<Retention>,
    elapsed: Duration,
    entry_attempt: Option<EntryAttempt>,
}
impl Emission {
    pub fn baseline(&self) -> &ReadableC {
        &self.baseline
    }
    pub fn candidate(&self) -> Option<&Candidate> {
        self.candidate.as_ref()
    }
    pub fn retention(&self) -> Option<&Retention> {
        self.retention.as_ref()
    }
    pub fn elapsed(&self) -> Duration {
        self.elapsed
    }
    pub fn entry_attempt(&self) -> Option<&EntryAttempt> {
        self.entry_attempt.as_ref()
    }
    pub fn selected(&self) -> &ReadableC {
        match (&self.candidate, &self.retention) {
            (Some(candidate), None) => candidate.output(),
            _ => &self.baseline,
        }
    }
    pub fn accepted(&self) -> bool {
        self.candidate.is_some() && self.retention.is_none()
    }
    pub fn into_selected(self) -> ReadableC {
        match (self.candidate, self.retention) {
            (Some(candidate), None) => candidate.output,
            _ => self.baseline,
        }
    }
}

/// Prefer a complete structured render, then a shorter function body. A
/// recovered induction variable may add one local while removing whole copied
/// lanes; the ordinary storage allocator still chooses names within each body.
/// Existing emission APIs retain their original policy and solver-free path.
fn cost(output: &ReadableC) -> (bool, usize, usize, usize) {
    let (locals, body, all) = super::pipeline::render_cost(output);
    (output.fallback_reason.is_some(), body, locals, all)
}

/// Checked control source before presentation folds, in the original
/// parameter namespace. Final signed-storage evidence keeps its own source.
pub fn source(output: &ReadableC) -> Result<std::sync::Arc<Program>, &'static str> {
    let snapshot = match &output.signed_storage_provenance {
        SignedStorageProvenance::Captured(snapshot) => snapshot,
        SignedStorageProvenance::NotCaptured => return Err("display source not captured"),
        SignedStorageProvenance::Unavailable(reason)
        | SignedStorageProvenance::Rejected(reason) => return Err(reason),
    };
    if let Some(lowering) = &output.load_consumer_lowering {
        if lowering.parameters() != output.parameters
            || lowering.validate().is_err()
            || !crate::transform::display_dce::validate(lowering.program(), &snapshot.source)
        {
            return Err("load-consumer source correspondence");
        }
        return Ok(lowering.shared_source());
    }
    Ok(snapshot.source.clone())
}

fn recover(
    baseline: ReadableC,
    options: ReadableOptions,
    solver: &Solver,
    start: Instant,
) -> Emission {
    let mut emission = Emission {
        baseline,
        candidate: None,
        retention: None,
        elapsed: Duration::ZERO,
        entry_attempt: None,
    };
    let retain = |emission: &mut Emission, reason| {
        emission.retention = Some(reason);
        emission.elapsed = start.elapsed();
    };
    let source = match source(&emission.baseline) {
        Ok(source) => source,
        Err(reason) => {
            retain(&mut emission, Retention::Provenance(reason));
            return emission;
        }
    };
    let recovery = match loop_recovery::recover_before(
        &source,
        &emission.baseline.parameters,
        solver,
        start + Duration::from_secs(10),
    ) {
        loop_recovery::Outcome::Recovered(recovered) => {
            emission.entry_attempt = Some(recovered.entry_attempt().clone());
            Recovery::Lanes(recovered)
        }
        loop_recovery::Outcome::Retained {
            reason: loop_recovery::Reason::NoGroups,
            ..
        } => {
            match crate::transform::guarded_regions::recover_with_deadline(
                &source,
                &emission.baseline.parameters,
                solver,
                start + Duration::from_secs(10),
            ) {
                Ok(Some(recovered)) => Recovery::Guarded(Box::new(recovered)),
                Ok(None) => {
                    if emission.baseline.fallback_reason.is_none() {
                        retain(
                            &mut emission,
                            Retention::Recovery(loop_recovery::Reason::NoGroups),
                        );
                        return emission;
                    }
                    match crate::transform::loop_latches::recover_with_deadline(
                        &source,
                        &emission.baseline.parameters,
                        solver,
                        start + Duration::from_secs(10),
                    ) {
                        Ok(Some(recovered)) => Recovery::Latches(Box::new(recovered)),
                        Ok(None) => {
                            retain(
                                &mut emission,
                                Retention::Recovery(loop_recovery::Reason::NoGroups),
                            );
                            return emission;
                        }
                        Err(error) => {
                            retain(&mut emission, Retention::Latches(error));
                            return emission;
                        }
                    }
                }
                Err(error) => {
                    retain(&mut emission, Retention::Guarded(error));
                    return emission;
                }
            }
        }
        loop_recovery::Outcome::Retained { reason, .. } => {
            retain(&mut emission, Retention::Recovery(reason));
            return emission;
        }
    };
    let output = match super::emit_readable_c_with_storage_provenance(recovery.program(), options) {
        Ok(output) => output,
        Err(error) => {
            retain(&mut emission, Retention::Rendering(error));
            return emission;
        }
    };
    if output.parameters != emission.baseline.parameters {
        retain(&mut emission, Retention::Parameters);
        return emission;
    }
    let improves = cost(&output) < cost(&emission.baseline);
    emission.candidate = Some(Candidate { output, recovery });
    if !improves {
        emission.retention = Some(Retention::Quality);
    }
    emission.elapsed = start.elapsed();
    emission
}

pub fn emit_readable_c(
    source: &Program,
    options: ReadableOptions,
    solver: &Solver,
) -> Result<Emission, ReadableError> {
    let start = Instant::now();
    Ok(recover(
        super::emit_readable_c_with_storage_provenance(source, options)?,
        options,
        solver,
        start,
    ))
}
pub fn emit_middle_c(
    source: &Function,
    options: ReadableOptions,
    solver: &Solver,
) -> Result<Emission, ReadableError> {
    let start = Instant::now();
    Ok(recover(
        super::emit_middle_c_with_storage_provenance(source, options)?,
        options,
        solver,
        start,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::{Control, Expr, IrInstruction};

    #[test]
    fn latch_local_failure_keeps_unknown_and_never_claims_a_global_counterexample() {
        use crate::transform::{loop_latches::Error as L, region_rewrite::Error as R};
        use crate::verification::{
            block_verify::region::{
                Counterexample, Verdict,
                composition::{Failure, Kind},
            },
            verify::UnknownReason,
        };
        for error in [
            L::Unknown(UnknownReason::SolverTimeout),
            L::Rewrite(R::Unknown(UnknownReason::SolverUnknown)),
            L::Rewrite(R::Unproved(Box::new(Failure {
                cut: 1,
                kind: Kind::Correspondence,
                checked: 1,
                total: 2,
                verdict: Verdict::Unknown(UnknownReason::SolverTimeout),
            }))),
        ] {
            assert_eq!(Retention::Latches(error).kind(), "unknown");
        }
        let report = |value| {
            Program::new(
                0,
                0,
                vec![IrInstruction {
                    address: 0,
                    size: 1,
                    assignments: vec![],
                    control: Control::Return(Expr::Const(value)),
                }],
            )
            .unwrap()
            .run_with_memory(&[], 0, &[], 1)
            .unwrap()
        };
        let local = L::Rewrite(R::Unproved(Box::new(Failure {
            cut: 1,
            kind: Kind::Correspondence,
            checked: 1,
            total: 2,
            verdict: Verdict::Counterexample(Box::new(Counterexample {
                before_registers: vec![],
                after_registers: vec![],
                memory_base: 0,
                memory: vec![],
                before: report(0),
                after: report(1),
            })),
        })));
        assert_eq!(Retention::Latches(local).kind(), "recovery_unavailable");
    }

    #[test]
    fn no_lane_group_keeps_the_exact_baseline_without_starting_a_solver() {
        let source = Program::new(
            0,
            1,
            vec![IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![],
                control: Control::Return(Expr::Const(42)),
            }],
        )
        .unwrap();
        let options = ReadableOptions::default();
        let baseline =
            super::super::emit_readable_c_with_storage_provenance(&source, options).unwrap();
        let output = emit_readable_c(&source, options, &Solver::new("/missing/solver")).unwrap();
        assert!(!output.accepted());
        assert!(output.candidate().is_none());
        assert!(matches!(output.retention(), Some(Retention::Recovery(_))));
        assert_eq!(output.selected().code, baseline.code);
        assert_eq!(output.selected().parameters, baseline.parameters);
    }

    #[test]
    fn control_source_checks_the_load_lowering_and_its_actual_display_successor() {
        use crate::model::ir::{Assignment, BinaryOp as B, Reg, Width};
        let render = |constant| {
            let program = Program::new(
                0,
                4,
                vec![
                    IrInstruction {
                        address: 0,
                        size: 1,
                        assignments: vec![Assignment {
                            destination: Reg(1).into(),
                            value: Expr::load(Expr::Register(Reg(0)), Width::U64),
                        }],
                        control: Control::Next,
                    },
                    IrInstruction {
                        address: 1,
                        size: 1,
                        assignments: vec![Assignment {
                            destination: Reg(3).into(),
                            value: Expr::load(
                                Expr::binary(B::Add, Expr::Register(Reg(0)), Expr::Const(8)),
                                Width::U64,
                            ),
                        }],
                        control: Control::Next,
                    },
                    IrInstruction {
                        address: 2,
                        size: 1,
                        assignments: vec![Assignment {
                            destination: Reg(2).into(),
                            value: Expr::binary(
                                B::Add,
                                Expr::binary(B::And, Expr::Register(Reg(1)), Expr::Const(3)),
                                Expr::Const(constant),
                            ),
                        }],
                        control: Control::Return(Expr::binary(
                            B::Xor,
                            Expr::Register(Reg(2)),
                            Expr::Register(Reg(3)),
                        )),
                    },
                ],
            )
            .unwrap();
            let output = super::super::emit_readable_c_with_storage_provenance(
                &program,
                ReadableOptions::default(),
            )
            .unwrap();
            (output, program)
        };
        let (mut output, _) = render(1);
        source(&output).unwrap();
        let (_, foreign) = render(7);
        let lowering =
            crate::transform::load_consumer::lower(&foreign, &output.parameters).unwrap();
        output.load_consumer_lowering = Some(std::sync::Arc::new(lowering));
        assert_eq!(
            source(&output).unwrap_err(),
            "load-consumer source correspondence"
        );
    }
}
