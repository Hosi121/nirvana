//! C11 emission. Unsupported structured shapes retain explicit goto control flow.

use std::fmt::Write;

use crate::control_flow::cfg::{BlockId, Target};
use crate::model::ir::{Control, Program};
use crate::transform::sequence::SequenceError;

mod compact;
pub(crate) use compact::expression as compact_expression;
pub(crate) mod integer;
mod sequence;
mod ssa;
use crate::codegen::loop_labels::LoopLabels;
use crate::control_flow::structure::{Node, StructureError, StructureStats, StructuredFunction};
use crate::control_flow::structure_verify::StructureEvidence;
pub(crate) use crate::transform::sequence::validate_program;
pub(crate) use sequence::Expressions;

pub(crate) const MEMORY_HELPERS: &str = r#"
#include <stdlib.h>
struct nirvana_memory { uint8_t *bytes; uint64_t base, size; };
static inline uint64_t nirvana_offset(struct nirvana_memory *m, uint64_t address, uint64_t width) {
    if (width == 0 || address > UINT64_MAX - (width - 1) || address < m->base || width > m->size || address - m->base > m->size - width) abort();
    return address - m->base;
}
static inline uint64_t nirvana_load(struct nirvana_memory *m, uint64_t address, unsigned width) {
    uint64_t offset = nirvana_offset(m, address, width), value = 0;
    for (unsigned i = 0; i < width; ++i) value |= (uint64_t)m->bytes[offset + i] << (i * 8);
    return value;
}
static inline void nirvana_store(struct nirvana_memory *m, uint64_t address, unsigned width, uint64_t value) {
    uint64_t offset = nirvana_offset(m, address, width);
    for (unsigned i = 0; i < width; ++i) m->bytes[offset + i] = (uint8_t)(value >> (i * 8));
}
"#;

pub(crate) const MEMORY_CHECK_HELPER: &str = r#"
static inline uint64_t nirvana_check_memory(struct nirvana_memory *m, uint64_t address, uint64_t width, unsigned alignment, unsigned access) {
    (void)access;
    (void)nirvana_offset(m, address, width);
    if (address & (alignment - UINT64_C(1))) abort();
    return address;
}
"#;

pub(crate) fn memory_check_expression(
    check: crate::model::ir::MemoryCheck,
    address: &str,
) -> String {
    let access = match check.access() {
        crate::model::ir::AccessKind::Read => 1,
        crate::model::ir::AccessKind::Write => 2,
    };
    format!(
        "nirvana_check_memory(&m, {address}, {}, {}, {access})",
        check.width().bytes(),
        check.alignment()
    )
}

#[derive(Clone, Debug)]
pub struct COutput {
    pub code: String,
    /// None means that structured recovery succeeded.
    pub fallback_reason: Option<StructureError>,
    pub structure_stats: Option<StructureStats>,
    /// Evidence for the Node AST before C rendering, not a C certificate.
    pub structure_evidence: Option<StructureEvidence>,
}

/// Render full guest-register state, preserving ordered reads and lazy arms.
/// Resource exhaustion returns an error without exposing partial C output.
pub fn emit_c(program: &Program) -> Result<COutput, SequenceError> {
    validate_program(program)?;
    let expressions = Expressions::new(program);
    let mut code = String::from("#include <stdint.h>\n");
    integer::append_helpers(program, &mut code);
    if program.uses_memory() {
        code.push_str(MEMORY_HELPERS);
        if program.uses_memory_checks() {
            code.push_str(MEMORY_CHECK_HELPER);
        }
        code.push_str("\nuint64_t nirvana_fn(uint64_t *r, uint8_t *memory, uint64_t base, uint64_t size) {\n    struct nirvana_memory m = {memory, base, size};\n    (void)m;\n    (void)r;\n");
    } else {
        code.push_str("\nuint64_t nirvana_fn(uint64_t *r) {\n    (void)r;\n");
    }
    let (fallback_reason, structure_stats, structure_evidence) =
        match StructuredFunction::recover(program) {
            Ok(function) => {
                let reason = if let Some(labels) = LoopLabels::analyze(function.body()) {
                    let mut body = String::new();
                    match emit_nodes(function.body(), 1, &labels, &expressions, &mut body) {
                        Ok(()) => {
                            code.push_str(&body);
                            None
                        }
                        Err(RenderError::Sequence(error)) => return Err(error),
                        Err(RenderError::Labels) => {
                            emit_gotos(program, &expressions, &mut code)?;
                            Some(StructureError::LoopLabelsUnavailable)
                        }
                    }
                } else {
                    emit_gotos(program, &expressions, &mut code)?;
                    Some(StructureError::LoopLabelsUnavailable)
                };
                (reason, Some(function.stats()), Some(function.evidence()))
            }
            Err(reason) => {
                emit_gotos(program, &expressions, &mut code)?;
                (Some(reason), None, None)
            }
        };
    code.push_str("}\n");
    Ok(COutput {
        code,
        fallback_reason,
        structure_stats,
        structure_evidence,
    })
}

fn line(code: &mut String, indent: usize, text: &str) {
    writeln!(code, "{}{text}", "    ".repeat(indent)).unwrap();
}

enum RenderError {
    Sequence(SequenceError),
    Labels,
}
impl From<SequenceError> for RenderError {
    fn from(error: SequenceError) -> Self {
        Self::Sequence(error)
    }
}

fn emit_nodes(
    nodes: &[Node],
    indent: usize,
    labels: &LoopLabels<'_>,
    expressions: &Expressions,
    code: &mut String,
) -> Result<(), RenderError> {
    for node in nodes {
        match node {
            Node::Evaluate(value) => expressions.statement(code, indent, value, "(void)(", ");")?,
            Node::Step {
                address,
                assignments: statements,
            } => {
                line(code, indent, &format!("/* {address:#x} */"));
                expressions.assignments(code, indent, statements)?;
            }
            Node::If {
                condition,
                taken,
                not_taken,
            } => {
                if taken.is_empty() && not_taken.is_empty() {
                    expressions.statement(code, indent, condition, "(void)(", ");")?;
                    continue;
                }
                let (inner, condition) = expressions.begin(code, indent, condition)?;
                let (condition, first, second) = if taken.is_empty() {
                    (format!("!({condition})"), not_taken, taken)
                } else {
                    (condition, taken, not_taken)
                };
                line(code, inner, &format!("if ({condition}) {{"));
                emit_nodes(first, inner + 1, labels, expressions, code)?;
                if !second.is_empty() {
                    line(code, inner, "} else {");
                    emit_nodes(second, inner + 1, labels, expressions, code)?;
                }
                line(code, inner, "}");
                expressions.end(code, indent, inner);
            }
            Node::Loop(body) => {
                labels.loop_id(node).ok_or(RenderError::Labels)?;
                if let Some(label) = labels.continue_label(node) {
                    line(code, indent, &format!("{label}: ;"));
                }
                line(code, indent, "while (1) {");
                emit_nodes(body, indent + 1, labels, expressions, code)?;
                line(code, indent, "}");
                if let Some(label) = labels.break_label(node) {
                    line(code, indent, &format!("{label}: ;"));
                }
            }
            Node::Break => line(code, indent, "break;"),
            Node::Continue => line(code, indent, "continue;"),
            Node::BreakOuter { .. } | Node::ContinueOuter { .. } => {
                let target = labels.target(node).ok_or(RenderError::Labels)?;
                line(code, indent, &format!("goto {target};"));
            }
            Node::Return(value) => expressions.statement(code, indent, value, "return ", ";")?,
        }
    }
    Ok(())
}

fn emit_gotos(
    program: &Program,
    expressions: &Expressions,
    code: &mut String,
) -> Result<(), SequenceError> {
    let cfg = program.cfg();
    let block_at = |address| cfg.block_at(address).expect("validated destination");
    line(code, 1, &format!("goto {};", cfg.entry()));
    for id in cfg.reachable_blocks() {
        let block = cfg.block(id);
        writeln!(code, "{id}:").unwrap();
        for instruction in &program.instructions()[block.instructions.clone()] {
            line(code, 1, &format!("/* {:#x} */", instruction.address));
            expressions.assignments(code, 1, &instruction.assignments)?;
        }
        let instruction = &program.instructions()[block.instructions.end - 1];
        match &instruction.control {
            Control::Next => emit_jump(
                code,
                block_at(instruction.address + u64::from(instruction.size)),
            ),
            Control::Jump(target) => emit_jump(code, block_at(*target)),
            Control::Branch { condition, target } => {
                expressions.statement(
                    code,
                    1,
                    condition,
                    "if (",
                    &format!(") goto {};", block_at(*target)),
                )?;
                emit_jump(
                    code,
                    block_at(instruction.address + u64::from(instruction.size)),
                );
            }
            Control::Return(value) => expressions.statement(code, 1, value, "return ", ";")?,
        }
        debug_assert!(
            block
                .successors
                .iter()
                .all(|edge| matches!(edge.target, Target::Block(_)))
        );
    }
    Ok(())
}

fn emit_jump(code: &mut String, target: BlockId) {
    line(code, 1, &format!("goto {target};"));
}
