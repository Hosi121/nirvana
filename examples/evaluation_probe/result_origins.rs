//! Observe semantic result definitions in the selected final display snapshot.
//! This quality record does not participate in candidate selection or proofs.
use super::storage_artifacts::{Failure, Text, quote};
use nirvana::{
    ir::Reg,
    middle_ir::{Function, ResultDestination as D, ResultKind as K},
    readable::{ReadableC, SignedStorageProvenance},
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const MODEL: &str = "nirvana-selected-result-origins-v1";
const FILE: &str = "selected-result-origins.json";

fn kind(kind: K) -> (&'static str, Option<u32>) {
    match kind {
        K::PopulationCount => ("population-count", None),
        K::LeadingZeros(w) => ("leading-zeros", Some(w.bits())),
        K::TrailingZeros(w) => ("trailing-zeros", Some(w.bits())),
        K::UnsignedQuotient => ("unsigned-quotient", None),
        K::SignedQuotient => ("signed-quotient", None),
        K::UnsignedRemainder => ("unsigned-remainder", None),
        K::SignedRemainder => ("signed-remainder", None),
    }
}

fn build(output: &ReadableC) -> Result<(String, String), Failure> {
    let SignedStorageProvenance::Captured(snapshot) = &output.signed_storage_provenance else {
        return Err(Failure::unavailable("final display source not captured"));
    };
    // Reuse the selected-storage membership checks, including duplicate members.
    super::selected_signed_storage::validate_locals(snapshot, output)?;
    let function =
        Function::from_low(&snapshot.source).map_err(|e| Failure::unavailable(e.to_string()))?;
    let origins = function
        .result_origins()
        .map_err(|e| Failure::unavailable(e.to_string()))?;
    let members: BTreeMap<_, _> = output
        .locals
        .iter()
        .enumerate()
        .flat_map(|(index, local)| local.registers.iter().map(move |r| (r.0, index)))
        .collect();
    let mut plain = BTreeSet::new();
    let mut conditional = BTreeSet::new();
    let mut materialized = 0;
    let mut records = Text(String::from("["));
    for (index, origin) in origins.records().iter().enumerate() {
        let (name, bits) = kind(origin.kind);
        let (destination, local) = match origin.destination {
            D::Register { register, version } => (
                format!(
                    "{{\"kind\":\"register\",\"register\":{},\"version\":{}}}",
                    register.0, version.0
                ),
                origin
                    .direct
                    .then(|| members.get(&register.0).copied())
                    .flatten(),
            ),
            D::MemoryValue(w) => (
                format!("{{\"kind\":\"memory-value\",\"bits\":{}}}", w.bits()),
                None,
            ),
            D::MemoryAddress => ("{\"kind\":\"memory-address\"}".into(), None),
            D::Return => ("{\"kind\":\"return\"}".into(), None),
            D::Branch => ("{\"kind\":\"branch\"}".into(), None),
        };
        if let Some(local) = local {
            materialized += 1;
            let group = if origin.conditional {
                &mut conditional
            } else {
                &mut plain
            };
            group.insert((local, origin.origin.site));
        }
        let operand = match origin.origin.operand {
            nirvana::middle_ir::Operand::Address => "address",
            nirvana::middle_ir::Operand::Value => "value",
            nirvana::middle_ir::Operand::Control => "control",
        };
        write!(records,
            "{}{{\"value\":{},\"kind\":{},\"input_bits\":{},\"origin\":{{\"instruction\":{},\"assignment\":{},\"operand\":{}}},\"destination\":{destination},\"direct\":{},\"conditional\":{},\"local\":{}}}",
            if index==0 { "" } else { "," }, origin.value.0, quote(name),
            bits.map_or("null".into(), |n| n.to_string()), origin.origin.site.instruction,
            origin.origin.site.assignment.map_or("null".into(), |n| n.to_string()), quote(operand),
            origin.direct, origin.conditional, local.map_or("null".into(), |n| n.to_string()))
            .map_err(|_| Failure::unavailable("result-origin artifact limit"))?;
    }
    records
        .write_char(']')
        .map_err(|_| Failure::unavailable("result-origin artifact limit"))?;
    let mut definitions = vec![[0usize; 3]; output.locals.len()];
    for block in &function.ssa().blocks {
        for point in &block.points {
            let Some(version) = point.definition else {
                continue;
            };
            let Some(nirvana::ssa::Definition::Assignment { register, .. }) =
                function.ssa().values.get(version.0)
            else {
                return Err(Failure::invalid("result-origin SSA definition"));
            };
            let Some(&local) = members.get(&register.0) else {
                continue;
            };
            let field = if plain.contains(&(local, point.site)) {
                0
            } else if conditional.contains(&(local, point.site)) {
                1
            } else {
                2
            };
            definitions[local][field] += 1;
        }
    }
    let mixed = definitions
        .iter()
        .filter(|n| n[0] + n[1] > 0 && n[2] > 0)
        .count();
    let mut locals = Text(String::from("["));
    for (index, (local, counts)) in output.locals.iter().zip(definitions).enumerate() {
        let registers: Vec<_> = local.registers.iter().map(|Reg(r)| r).collect();
        write!(locals, "{}{{\"name\":{},\"registers\":{registers:?},\"plain_result_writes\":{},\"conditional_result_writes\":{},\"other_writes\":{}}}",
            if index==0 { "" } else { "," }, quote(&local.name), counts[0], counts[1], counts[2])
            .map_err(|_| Failure::unavailable("result-origin local artifact limit"))?;
    }
    locals
        .write_char(']')
        .map_err(|_| Failure::unavailable("result-origin local artifact limit"))?;
    let results = origins.records().len();
    let summary = format!(
        "{{\"results\":{results},\"materialized_results\":{materialized},\"expression_results\":{},\"locals_with_other_definitions\":{mixed}}}",
        results - materialized
    );
    let manifest = format!(
        "{{\"model\":\"{MODEL}\",\"scope\":\"selected-display-bindings-and-c-local-membership\",\"status\":\"measured\",\"source_phase\":\"selected-display\",\"input_ir\":\"selected-signed-input.ir.txt\",\"records\":{},\"locals\":{},\"summary\":{summary}}}",
        records.0, locals.0
    );
    Ok((manifest, summary))
}

pub(super) fn json(
    output: &ReadableC,
    source_available: bool,
    out: &std::path::Path,
) -> std::io::Result<String> {
    let result = if source_available {
        build(output)
    } else {
        Err(Failure::unavailable("selected display binding unavailable"))
    };
    let (status, reason, summary, manifest) = match result {
        Ok((manifest, summary)) => ("measured", "null".into(), summary, manifest),
        Err(Failure(_, reason)) => {
            let reason = quote(&reason);
            (
                "unavailable",
                reason.clone(),
                "null".into(),
                format!("{{\"model\":\"{MODEL}\",\"status\":\"unavailable\",\"reason\":{reason}}}"),
            )
        }
    };
    std::fs::write(out.join(FILE), manifest)?;
    Ok(format!(
        "{{\"model\":\"{MODEL}\",\"status\":\"{status}\",\"file\":\"{FILE}\",\"summary\":{summary},\"reason\":{reason}}}"
    ))
}
