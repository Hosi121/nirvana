//! Endpoint observations for the selected loop candidate; machine prefixes
//! retain their existing stage contract and original instruction budgets.
use nirvana::{
    ir::{AccessKind, Program, RunReport, RunStatus},
    readable::loop_recovery::Emission,
};
use std::{fmt::Write, path::Path};

#[path = "loop_recovery/proof.rs"]
mod proof;

const MAX_RECORD_BYTES: usize = 16 * 1024 * 1024;

pub(super) struct Stage<'a> {
    emission: &'a Emission,
    limit: usize,
    cases: usize,
    observations: usize,
    status: &'static str,
    records: String,
    failure: Option<String>,
}
impl<'a> Stage<'a> {
    pub fn new(emission: &'a Emission, limit: usize) -> Self {
        Self {
            emission,
            limit,
            cases: 0,
            observations: 0,
            status: if emission.candidate().is_some() {
                "passed"
            } else {
                "not_applied"
            },
            records: String::new(),
            failure: None,
        }
    }
    pub fn observe(&mut self, input: &[u64], ram: &[u8], machine: &RunReport) {
        let case = self.cases;
        self.cases += 1;
        if self.status != "passed" {
            return;
        }
        let Some(candidate) = self.emission.candidate() else {
            return;
        };
        let recovery = candidate.recovery();
        for initial in [0, u64::MAX] {
            let mut display_input = vec![initial; recovery.source().register_count()];
            for (slot, &value) in display_input.iter_mut().zip(input) {
                *slot = value;
            }
            let run = || {
                let final_input = recovery
                    .extend_input(&display_input, initial)
                    .map_err(|e| e.to_string())?;
                let display = recovery
                    .source()
                    .run_with_memory(&display_input, super::BASE, ram, self.limit)
                    .map_err(|e| e.to_string())?;
                let recovered = recovery
                    .program()
                    .run_with_memory(&final_input, super::BASE, ram, self.limit)
                    .map_err(|e| e.to_string())?;
                Ok::<_, String>((display, recovered))
            };
            let (display, recovered) = match run() {
                Ok(pair) => pair,
                Err(error) => {
                    self.status = "rejected";
                    self.failure = Some(error);
                    return;
                }
            };
            let row = format!(
                "{{\"case\":{case},\"initial\":{initial},\"input\":{input:?},\"ram\":\"{}\",\"machine\":{},\"display\":{},\"recovered\":{}}}\n",
                hex(ram),
                endpoint(machine),
                endpoint(&display),
                endpoint(&recovered)
            );
            if self.records.len().saturating_add(row.len()) > MAX_RECORD_BYTES {
                self.status = "budget_exhausted";
                self.failure = Some("loop endpoint record budget".into());
                return;
            }
            self.records.push_str(&row);
            self.observations += 2;
            if [&machine.status, &display.status, &recovered.status]
                .contains(&&RunStatus::Suspended)
            {
                self.status = "budget_exhausted";
                self.failure = Some(format!(
                    "endpoint suspension at case {case}; step budgets are independent"
                ));
                return;
            }
            if !same_endpoint(machine, &display) || !same_endpoint(machine, &recovered) {
                self.status = "counterexample";
                self.failure = Some(format!(
                    "loop endpoint mismatch at case {case}, private initializer {initial}"
                ));
                return;
            }
        }
    }
    pub fn json(&self, out: &Path) -> std::io::Result<String> {
        let emission = self.emission;
        let retained = emission
            .retention()
            .map_or("null".into(), |r| format!("{:?}", r.kind()));
        let baseline = emission.baseline();
        let candidate = if let Some(candidate) = emission.candidate() {
            let recovery = candidate.recovery();
            for (name, program) in [
                ("loop-source.ir.txt", recovery.source()),
                ("loop-recovered.ir.txt", recovery.program()),
            ] {
                std::fs::write(out.join(name), program_text(program))?;
            }
            std::fs::write(out.join("loop-baseline.c"), &baseline.code)?;
            std::fs::write(out.join("loop-candidate.c"), &candidate.output().code)?;
            std::fs::write(out.join("loop-endpoints.jsonl"), &self.records)?;
            let details = proof::write(recovery, out)?;
            let proof::Details {
                kind,
                model,
                lanes,
                completion,
                region,
                group,
                method,
                checked,
                entry,
                context_model,
                context,
            } = details;
            let lanes = lanes.map_or("null".into(), |n| n.to_string());
            let parameters: Vec<_> = recovery.parameters().iter().map(|r| r.0).collect();
            format!(
                "{{\"kind\":\"{kind}\",\"proposal_model\":\"{model}\",\"lanes\":{lanes},\"dense_source_ir\":\"loop-dense-source.ir.txt\",\"dense_candidate_ir\":\"loop-dense-candidate.ir.txt\",\"entry_invariants\":{entry},\"source_registers\":{},\"program_registers\":{},\"parameters\":{parameters:?},\"group\":{},\"structured\":{},\"locals\":{},\"completion\":\"{completion}\",\"region\":{region},\"proof_method\":\"{method}\",\"checked\":{checked},\"context_model\":\"{}\",\"outside_instructions\":{},\"original_region_instructions\":{},\"candidate_region_instructions\":{},\"future_reads_checked\":{},\"source_ir\":\"loop-source.ir.txt\",\"program_ir\":\"loop-recovered.ir.txt\",\"baseline_c\":\"loop-baseline.c\",\"candidate_c\":\"loop-candidate.c\",\"states\":\"loop-endpoints.jsonl\"}}",
                recovery.source().register_count(),
                recovery.program().register_count(),
                group,
                candidate.output().fallback_reason.is_none(),
                candidate.output().locals.len(),
                context_model,
                context.outside_instructions,
                context.original_region_instructions,
                context.candidate_region_instructions,
                context.excluded_continuation_reads_checked
            )
        } else {
            "null".into()
        };
        let witness = if let Some(failure) = &self.failure {
            std::fs::write(out.join("loop-recovery.witness.txt"), failure)?;
            "\"loop-recovery.witness.txt\""
        } else {
            "null"
        };
        let attempt = entry_attempt_json(emission);
        Ok(format!(
            "{{\"schema\":\"nirvana-loop-recovery-evaluation-v4\",\"model\":\"{}\",\"contract\":\"return-all-ram-first-fault-v1\",\"selected\":{},\"retention\":{retained},\"attempt_seconds\":{},\"entry_attempt\":{attempt},\"baseline\":{{\"structured\":{},\"locals\":{}}},\"candidate\":{candidate},\"endpoint\":{{\"status\":\"{}\",\"cases\":{},\"observations\":{},\"step_limit\":{},\"private_initializers\":[0,{}],\"comparisons\":[\"display_zero\",\"recovered_zero\",\"display_ones\",\"recovered_ones\"],\"witness\":{witness}}}}}",
            nirvana::readable::loop_recovery::MODEL_ID,
            emission.accepted(),
            emission.elapsed().as_secs_f64(),
            baseline.fallback_reason.is_none(),
            baseline.locals.len(),
            self.status,
            self.cases,
            self.observations,
            self.limit,
            u64::MAX
        ))
    }
}
fn entry_attempt_json(emission: &Emission) -> String {
    let Some(attempt) = emission.entry_attempt() else {
        return "null".into();
    };
    let phase = match attempt.phase {
        Some(nirvana::block_verify::region::invariants::Phase::Base) => "\"base\"",
        Some(nirvana::block_verify::region::invariants::Phase::Feedback) => "\"feedback\"",
        None => "null",
    };
    let header = attempt
        .header
        .map_or("null".into(), |header| header.to_string());
    let origin = if attempt.before_lanes == 2 {
        ",\"origin\":\"paired_base\""
    } else {
        ""
    };
    format!(
        "{{\"status\":\"{}\",\"phase\":{phase},\"header\":{header},\"normalizers\":{},\"before_lanes\":{},\"after_lanes\":{},\"seconds\":{}{origin}}}",
        attempt.status.kind(),
        attempt.normalizers,
        attempt.before_lanes,
        attempt.after_lanes,
        attempt.elapsed.as_secs_f64()
    )
}
fn entry_invariants_json(
    recovery: &nirvana::transform::loop_recovery::Recovered,
    out: &Path,
) -> std::io::Result<String> {
    use nirvana::block_verify::region::invariants::{MODEL_ID, Phase};
    let region = recovery
        .contextual()
        .verified_region()
        .proposal()
        .source_region();
    let Some(certificate) = region.entry_invariants() else {
        return Ok("null".into());
    };
    let problem = certificate.problem();
    std::fs::write(
        out.join("loop-entry-source.ir.txt"),
        program_text(problem.source()),
    )?;
    std::fs::write(
        out.join("loop-entry-normalizers.ir.txt"),
        format!("{:#?}\n", problem.normalizers()),
    )?;
    for (phase, name) in [(Phase::Base, "base"), (Phase::Feedback, "feedback")] {
        std::fs::write(
            out.join(format!("loop-entry-{name}.smt2")),
            problem.query(phase).smt2(),
        )?;
    }
    Ok(format!(
        "{{\"model\":\"{MODEL_ID}\",\"header\":{},\"source_registers\":{},\"normalizers\":{},\"base\":\"unsat\",\"feedback\":\"unsat\",\"source_ir\":\"loop-entry-source.ir.txt\",\"normalizers_ir\":\"loop-entry-normalizers.ir.txt\",\"base_smt\":\"loop-entry-base.smt2\",\"feedback_smt\":\"loop-entry-feedback.smt2\"}}",
        problem.header(),
        problem.source().register_count(),
        problem.normalizers().len()
    ))
}
fn hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(text, "{byte:02x}").unwrap();
    }
    text
}
fn endpoint(report: &RunReport) -> String {
    let status = match report.status {
        RunStatus::Returned(value) => format!("{{\"kind\":\"returned\",\"value\":{value}}}"),
        RunStatus::Fault(fault) => format!(
            "{{\"kind\":\"fault\",\"address\":{},\"access\":\"{}\",\"width\":{}}}",
            fault.address,
            if fault.access == AccessKind::Read {
                "read"
            } else {
                "write"
            },
            fault.width.bytes()
        ),
        RunStatus::Suspended => "{\"kind\":\"suspended\"}".into(),
    };
    format!(
        "{{\"status\":{status},\"memory\":\"{}\"}}",
        hex(&report.state.memory)
    )
}
fn same_endpoint(a: &RunReport, b: &RunReport) -> bool {
    a.status == b.status && a.state.memory == b.state.memory
}
fn program_text(program: &Program) -> String {
    format!(
        "entry={} registers={}\n{:#?}\n",
        program.cfg().block(program.cfg().entry()).start,
        program.register_count(),
        program.instructions()
    )
}
