use nirvana::readable::loop_recovery::Recovery;
use nirvana::transform::{
    guarded_regions,
    rolled_loop::{self, EquivalenceProof},
};
use std::path::Path;

pub(super) struct Details<'a> {
    pub kind: &'static str,
    pub model: &'static str,
    pub lanes: usize,
    pub group: usize,
    pub method: &'static str,
    pub checked: usize,
    pub entry: String,
    pub context_model: &'static str,
    pub context: &'a guarded_regions::FrameEvidence,
}
pub(super) fn write<'a>(recovery: &'a Recovery, out: &Path) -> std::io::Result<Details<'a>> {
    std::fs::write(
        out.join("loop-dense-source.ir.txt"),
        super::program_text(recovery.prepared().compact().program()),
    )?;
    match recovery {
        Recovery::Lanes(recovery) => {
            let verified = recovery.contextual().verified_region();
            std::fs::write(
                out.join("loop-dense-candidate.ir.txt"),
                super::program_text(recovery.contextual().program()),
            )?;
            std::fs::write(
                out.join("loop-completion.smt2"),
                verified.completion_query().smt2(),
            )?;
            std::fs::write(out.join("loop-comparison.smt2"), verified.query().smt2())?;
            let (method, checked) = match verified.equivalence_proof() {
                EquivalenceProof::ExhaustivePartitions { checked } => {
                    let problem = verified
                        .proposal()
                        .verification_problem()
                        .map_err(std::io::Error::other)?;
                    let partitions = problem.input_partitions().map_err(std::io::Error::other)?;
                    let scripts: Box<dyn Iterator<Item = String> + '_> = match &partitions {
                        Some(parts) => Box::new(parts.smt2()),
                        None => Box::new(verified.query().partition_smt2()),
                    };
                    let mut count = 0;
                    for (n, script) in scripts.enumerate() {
                        std::fs::write(out.join(format!("loop-part-{n}.smt2")), script)?;
                        count += 1;
                    }
                    if count != *checked {
                        return Err(std::io::Error::other("loop proof partition count"));
                    }
                    ("exhaustive_partitions", *checked)
                }
                EquivalenceProof::CutComposition(certificate) => {
                    for (n, o) in certificate.problem().obligations().iter().enumerate() {
                        std::fs::write(out.join(format!("loop-cut-{n}.smt2")), o.query().smt2())?;
                    }
                    ("cut_composition", certificate.checked())
                }
            };
            Ok(Details {
                kind: "load_update_store",
                model: rolled_loop::MODEL_ID,
                lanes: verified.proposal().lane_group().kernels.len(),
                group: recovery.group(),
                method,
                checked,
                entry: super::entry_invariants_json(recovery, out)?,
                context_model: rolled_loop::CONTEXT_MODEL_ID,
                context: recovery.contextual().evidence(),
            })
        }
        Recovery::Guarded(recovery) => {
            let v = recovery.verified();
            std::fs::write(
                out.join("loop-dense-candidate.ir.txt"),
                super::program_text(v.program()),
            )?;
            std::fs::write(
                out.join("loop-completion.smt2"),
                v.completion_query().smt2(),
            )?;
            std::fs::write(out.join("loop-comparison.smt2"), v.query().smt2())?;
            for (n, o) in v.proof().problem().obligations().iter().enumerate() {
                std::fs::write(out.join(format!("loop-cut-{n}.smt2")), o.query().smt2())?;
            }
            Ok(Details {
                kind: "guarded_regions",
                model: guarded_regions::MODEL_ID,
                lanes: v.proposal().entries().len(),
                group: 0,
                method: "cut_composition",
                checked: v.proof().checked(),
                entry: "null".into(),
                context_model: guarded_regions::CONTEXT_MODEL_ID,
                context: v.frame(),
            })
        }
    }
}
