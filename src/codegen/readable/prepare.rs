//! Prepare display expressions and structured candidates without changing the
//! reduced executable IR or its structure certificate.

use crate::control_flow::structure::{Node, StructureError, StructureStats, StructuredFunction};
use crate::control_flow::structure_verify::StructureEvidence;
use crate::dataflow::value_width::ValueWidths;
use crate::model::ir::{Assignment, BinaryOp, Control, Expr, Place, Program, Reg, Width};
use crate::transform::reduce::ReductionError;
use std::sync::Arc;

use super::provenance::{CapturePolicy, WidthAnalysis};
use super::structure_recovery::Retry;
use super::{StorageProvenance, WebRecovery, webs};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
pub(super) enum MemoryRecovery {
    Disabled,
    Registers,
    StoredExpressions,
    InvariantExpressions(usize),
}
impl MemoryRecovery {
    pub(super) fn rounds(self) -> usize {
        match self {
            Self::Disabled => 0,
            Self::Registers | Self::StoredExpressions => 1,
            Self::InvariantExpressions(rounds) => rounds.min(3),
        }
    }
}

#[derive(Clone)]
pub(super) struct PreparedFunction {
    pub program: Arc<Program>,
    pub widths: ValueWidths,
    pub storage_provenance: StorageProvenance,
    pub structure: Result<StructuredFunction, StructureError>,
    pub nodes: Option<Vec<Node>>,
    pub shared_nodes: Option<Vec<Node>>,
    pub source_evidence: Option<StructureEvidence>,
    pub source_stats: Option<StructureStats>,
    pub web_recovery: WebRecovery,
    pub load_mask_evidence: Option<crate::transform::load_mask::LoadMaskEvidence>,
    pub load_consumer_lowering: Option<std::sync::Arc<crate::transform::load_consumer::Lowering>>,
    pub expression_evidence: Option<crate::model::expression_ir::ExpressionEvidence>,
    pub semantic_evidence: Option<crate::model::semantic_ir::SemanticEvidence>,
    pub semantic_lowering: Option<std::sync::Arc<crate::model::semantic_ir::Lowering>>,
    pub ssa_constants: Option<crate::dataflow::ssa_constants::ConstantEvidence>,
    pub known_bits: Option<crate::dataflow::known_bits::BitEvidence>,
    pub memory_values: Option<crate::dataflow::memory_values::MemoryValueEvidence>,
    pub memory_value_rounds: Vec<crate::dataflow::memory_values::MemoryValueEvidence>,
}

type CheckedDisplay<E> = (
    Program,
    WidthAnalysis,
    Result<StructuredFunction, StructureError>,
    E,
);
fn checked_display<E>(
    retry: Retry<'_>,
    expanded: Program,
    structured_before: bool,
    evidence: E,
) -> Option<CheckedDisplay<E>> {
    let candidate = crate::transform::display_dce::propose(&expanded)?;
    if !crate::transform::display_dce::validate(&expanded, &candidate) {
        return None;
    }
    let structure = retry.recover(&candidate);
    if structured_before && structure.is_err() {
        return None;
    }
    let widths = WidthAnalysis::after_dce(&candidate);
    Some((candidate, widths, structure, evidence))
}

pub(super) fn prepare(
    original: &Program,
    selected: &webs::SelectedWebs,
    parameters: &[Reg],
    memory_recovery: MemoryRecovery,
    capture: CapturePolicy,
) -> Result<PreparedFunction, ReductionError> {
    let renamed = matches!(selected.recovery, WebRecovery::Applied { .. });
    match prepare_selected(original, parameters, selected, memory_recovery, capture) {
        Err(error) if renamed => prepare_original(
            original,
            parameters,
            WebRecovery::RenderingFallback(super::ReadableError::Reduction(error)),
            memory_recovery,
            capture,
        ),
        result => result,
    }
}

pub(super) fn prepare_original(
    original: &Program,
    parameters: &[Reg],
    recovery: WebRecovery,
    memory_recovery: MemoryRecovery,
    capture: CapturePolicy,
) -> Result<PreparedFunction, ReductionError> {
    prepare_selected(
        original,
        parameters,
        &webs::keep_original(original, recovery),
        memory_recovery,
        capture,
    )
}

fn prepare_selected(
    original: &Program,
    parameters: &[Reg],
    selected: &webs::SelectedWebs,
    memory_recovery: MemoryRecovery,
    capture: CapturePolicy,
) -> Result<PreparedFunction, ReductionError> {
    let input = selected.program.as_ref().unwrap_or(original);
    let retry = Retry::after(input, &selected.structure);
    let masked = crate::transform::load_mask::propose(input, parameters).and_then(|candidate| {
        crate::transform::load_mask::validate(input, &candidate, parameters)
            .ok()
            .map(|evidence| (candidate, evidence))
    });
    let input = masked.as_ref().map_or(input, |(program, _)| program);
    let widths = WidthAnalysis::before_presentation(input);
    let width = |reg| {
        if parameters.contains(&reg) {
            Width::U64
        } else {
            widths.width(reg)
        }
    };
    // A presentation copy keeps the executable IR and its checked structure
    // certificate intact. All dependency/view/allocation analyses see the same
    // expressions that will actually be printed.
    let program = presentation_program(input, &width)?;
    // Each paired rewrite has its own correspondence evidence. Recover a
    // fresh tree from that same program, while retaining the source certificate.
    let structure = if masked.is_some() {
        retry.recover(input)
    } else {
        selected.structure.clone()
    };
    let retry = Retry::after(input, &structure);
    // SSA facts cross predecessor edges and loop phis. Check the actual
    // constant rewrite and subsequent DCE before rebuilding structure/widths.
    let constants =
        crate::dataflow::ssa_constants::ConstantPlan::analyze(&program).and_then(|plan| {
            let (expanded, evidence) = plan.propose(&program)?;
            checked_display(retry, expanded, structure.is_ok(), evidence)
        });
    let (program, widths, structure, ssa_constants) = match constants {
        Some((program, widths, structure, evidence)) => {
            (program, widths, structure, Some(evidence))
        }
        None => (program, widths, structure, None),
    };
    let bits = crate::dataflow::known_bits::BitPlan::analyze(&program).and_then(|plan| {
        let (expanded, evidence) = plan.propose(&program)?;
        checked_display(retry, expanded, structure.is_ok(), evidence)
    });
    let (mut program, mut widths, mut structure, known_bits) = match bits {
        Some((p, w, s, e)) => (p, w, s, Some(e)),
        None => (program, widths, structure, None),
    };
    let mut memory_value_rounds = Vec::new();
    for _ in 0..memory_recovery.rounds() {
        let memory = match memory_recovery {
            MemoryRecovery::Disabled => None,
            MemoryRecovery::Registers => {
                crate::dataflow::memory_values::MemoryValuePlan::analyze_registers(&program)
            }
            MemoryRecovery::StoredExpressions => {
                crate::dataflow::memory_values::MemoryValuePlan::analyze_once(&program)
            }
            MemoryRecovery::InvariantExpressions(_) => {
                crate::dataflow::memory_values::MemoryValuePlan::analyze(&program)
            }
        }
        .and_then(|plan| {
            let lowered = plan.lower(&program)?;
            let bounds = ValueWidths::analyze(&lowered);
            let width = |reg| {
                if parameters.contains(&reg) {
                    Width::U64
                } else {
                    bounds.width(reg)
                }
            };
            // Reload identities can expose equal pure operands. Normalize
            // before dependency/allocation analysis and strict C diagnostics.
            let displayed = presentation_program(&lowered, &width).ok()?;
            checked_display(retry, displayed, structure.is_ok(), plan.evidence())
        });
        let Some((next, bounds, structured, evidence)) = memory else {
            break;
        };
        // Each round is checked against its actual predecessor, then gets
        // fresh SSA/MemorySSA on the next visit. Facts never justify themselves.
        program = next;
        widths = bounds;
        structure = structured;
        memory_value_rounds.push(evidence);
    }
    let memory_values = memory_value_rounds.first().copied();
    // Choose arithmetic before any read/liveness/allocation consumer. Explicit
    // snapshots retain historical numerators; independent DCE removes pure work.
    let arithmetic =
        crate::model::expression_ir::ExpressionPlan::analyze(&program).and_then(|plan| {
            checked_display(
                retry,
                plan.lower(&program)?,
                structure.is_ok(),
                plan.evidence(),
            )
        });
    let (program, widths, structure, expression_evidence) = match arithmetic {
        Some((program, widths, structure, evidence)) => {
            (program, widths, structure, Some(evidence))
        }
        None => (program, widths, structure, None),
    };
    let semantic = crate::model::semantic_ir::SemanticPlan::analyze(&program).and_then(|plan| {
        let lowering = std::sync::Arc::new(plan.lowering(&program)?);
        let (p, w, s, e) = checked_display(
            retry,
            lowering.program().clone(),
            structure.is_ok(),
            lowering.evidence(),
        )?;
        Some((p, w, s, e, lowering))
    });
    let (program, widths, structure, semantic_evidence, semantic_lowering) = match semantic {
        Some((p, w, s, e, lowering)) => (p, w, s, Some(e), Some(lowering)),
        None => (program, widths, structure, None, None),
    };
    // Preserve the semantic/control source; presentation folding has its own
    // checked pair and private-temporary contract, before final allocation.
    let check = |lowering: crate::transform::load_consumer::Lowering| {
        let lowering = Arc::new(lowering);
        checked_display(
            retry,
            lowering.program().clone(),
            structure.is_ok(),
            lowering,
        )
    };
    let consumers = crate::transform::load_consumer::lower_memory_values(&program, parameters)
        .and_then(&check)
        .or_else(|| {
            crate::transform::load_consumer::lower_with_stable_inputs(&program, parameters)
                .and_then(&check)
        })
        .or_else(|| crate::transform::load_consumer::lower(&program, parameters).and_then(check));
    let (program, widths, structure, load_consumer_lowering) = match consumers {
        Some((p, w, s, e)) => (p, w, s, Some(e)),
        None => (program, widths, structure, None),
    };
    let candidates = structure.as_ref().ok().map(|function| {
        let nodes = if expression_evidence.is_some()
            || semantic_evidence.is_some()
            || ssa_constants.is_some()
            || known_bits.is_some()
            || memory_values.is_some()
            || load_consumer_lowering.is_some()
        {
            function.body().to_vec()
        } else {
            let width = |reg| {
                if parameters.contains(&reg) {
                    Width::U64
                } else {
                    widths.width(reg)
                }
            };
            presentation_nodes(function.body(), &width)
        };
        // Exact program points are part of suffix equality: memory views
        // are proved at those points. Keep the original presentation tree
        // when the whole bounded pass cannot complete.
        let shared = crate::control_flow::branch_tail::factor(&nodes);
        (compact(&nodes), shared.map(|nodes| compact(&nodes)))
    });
    let (nodes, shared_nodes) = match candidates {
        Some((nodes, shared_nodes)) => (Some(nodes), shared_nodes),
        None => (None, None),
    };
    let program = Arc::new(program);
    let (widths, storage_provenance) = widths.finish(capture, input, &program);
    Ok(PreparedFunction {
        program,
        widths,
        storage_provenance,
        structure,
        nodes,
        shared_nodes,
        source_evidence: selected.source_evidence,
        source_stats: selected.source_stats,
        web_recovery: selected.recovery.clone(),
        load_mask_evidence: masked.map(|(_, evidence)| evidence),
        load_consumer_lowering,
        expression_evidence,
        semantic_evidence,
        semantic_lowering,
        ssa_constants,
        known_bits,
        memory_values,
        memory_value_rounds,
    })
}

pub(super) fn is_break(nodes: &[Node]) -> bool {
    matches!(nodes, [Node::Break])
}
pub(super) fn is_continue(nodes: &[Node]) -> bool {
    matches!(nodes, [Node::Continue])
}
pub(super) fn invert(condition: &Expr) -> Expr {
    // Preserve operand dependencies and all load evaluation. Algebraic folds
    // belong to presentation_program, before rendered_reads is computed.
    match condition {
        Expr::Binary(BinaryOp::Eq, a, b) => {
            Expr::binary(BinaryOp::Ne, (**a).clone(), (**b).clone())
        }
        Expr::Binary(BinaryOp::Ne, a, b) => {
            Expr::binary(BinaryOp::Eq, (**a).clone(), (**b).clone())
        }
        _ => Expr::binary(BinaryOp::Eq, condition.clone(), Expr::Const(0)),
    }
}

// Empty machine steps still exist in the executable reduced IR. They need no C
// statement; removing them here also exposes conventional loop guards.
fn compact(nodes: &[Node]) -> Vec<Node> {
    let mut result = Vec::new();
    for node in nodes {
        match node {
            Node::Step { assignments, .. } if assignments.is_empty() => {}
            Node::Loop(body) => result.push(Node::Loop(compact(body))),
            Node::If {
                condition,
                taken,
                not_taken,
            } => {
                let taken = compact(taken);
                let not_taken = compact(not_taken);
                if taken.is_empty() && not_taken.is_empty() {
                    result.push(Node::Evaluate(condition.clone()));
                } else if taken.is_empty() {
                    result.push(Node::If {
                        condition: invert(condition),
                        taken: not_taken,
                        not_taken: taken,
                    });
                } else if !not_taken.is_empty()
                    && !(is_continue(&taken) && is_break(&not_taken))
                    && !(is_break(&taken) && is_continue(&not_taken))
                    && exits(&not_taken)
                    && (not_taken.len() <= taken.len() || !exits(&taken))
                {
                    result.push(Node::If {
                        condition: invert(condition),
                        taken: not_taken,
                        not_taken: vec![],
                    });
                    result.extend(taken);
                } else if !not_taken.is_empty()
                    && exits(&taken)
                    && !(is_continue(&taken) && is_break(&not_taken))
                {
                    result.push(Node::If {
                        condition: condition.clone(),
                        taken,
                        not_taken: vec![],
                    });
                    result.extend(not_taken);
                } else {
                    result.push(Node::If {
                        condition: condition.clone(),
                        taken,
                        not_taken,
                    });
                }
            }
            _ => result.push(node.clone()),
        }
    }
    result
}

fn exits(nodes: &[Node]) -> bool {
    matches!(
        nodes.last(),
        Some(
            Node::Break
                | Node::Continue
                | Node::BreakOuter { .. }
                | Node::ContinueOuter { .. }
                | Node::Return(_)
        )
    )
}

fn presentation_assignment(a: &Assignment, width: &impl Fn(Reg) -> Width) -> Assignment {
    Assignment {
        destination: match &a.destination {
            Place::Register(reg) => Place::Register(*reg),
            Place::Memory {
                address,
                width: size,
            } => Place::Memory {
                address: crate::codegen::presentation::normalize(address, width),
                width: *size,
            },
        },
        value: crate::codegen::presentation::normalize(&a.value, width),
    }
}

fn presentation_program(
    program: &Program,
    width: &impl Fn(Reg) -> Width,
) -> Result<Program, ReductionError> {
    let mut instructions = program.instructions().to_vec();
    for instruction in &mut instructions {
        instruction.assignments = instruction
            .assignments
            .iter()
            .map(|a| presentation_assignment(a, width))
            .collect();
        match &mut instruction.control {
            Control::Branch { condition, .. } | Control::Return(condition) => {
                *condition = crate::codegen::presentation::normalize(condition, width);
            }
            _ => {}
        }
    }
    Program::new(
        program.cfg().block(program.cfg().entry()).start,
        program.register_count(),
        instructions,
    )
    .map_err(ReductionError::Program)
}

fn presentation_nodes(nodes: &[Node], width: &impl Fn(Reg) -> Width) -> Vec<Node> {
    nodes
        .iter()
        .map(|node| match node {
            Node::Evaluate(value) => {
                Node::Evaluate(crate::codegen::presentation::normalize(value, width))
            }
            Node::Return(value) => {
                Node::Return(crate::codegen::presentation::normalize(value, width))
            }
            Node::Step {
                address,
                assignments,
            } => Node::Step {
                address: *address,
                assignments: assignments
                    .iter()
                    .map(|a| presentation_assignment(a, width))
                    .collect(),
            },
            Node::If {
                condition,
                taken,
                not_taken,
            } => Node::If {
                condition: crate::codegen::presentation::normalize(condition, width),
                taken: presentation_nodes(taken, width),
                not_taken: presentation_nodes(not_taken, width),
            },
            Node::Loop(body) => Node::Loop(presentation_nodes(body, width)),
            _ => node.clone(),
        })
        .collect()
}
