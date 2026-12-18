//! Single-successor effects that do not need the full local assignment plan.
//! Every step still has a label and a budget check before its first effect.
use super::*;
use crate::binary::x86;
use crate::codegen::module_outline::StepSite;
use crate::model::ir::{Assignment, IrInstruction, Place, Reg, UnaryOp, Width};
use operands::Bindings;

pub(super) struct Step<'a, 'l> {
    insn: &'a IrInstruction,
    bindings: Bindings<'l>,
    statement: String,
    mirrored: Option<Reg>,
    stored: Option<Width>,
}

impl<'a, 'l> Step<'a, 'l> {
    pub fn recover(
        renderer: &mut Renderer<'a>,
        expr: &Expressions,
        local: Option<&'l Locals>,
        pc: u64,
        next: Option<&StepSite>,
    ) -> Result<Option<Self>, String> {
        let Instruction::Core(insn) = renderer.instructions[&pc] else {
            return Ok(None);
        };
        if insn.control != Control::Next || renderer.keys.at(pc).next().is_some() {
            return Ok(None);
        }
        let bindings = if let Some(next) = next {
            if local
                .and_then(|p| p.steps.get(&pc))
                .is_some_and(|s| !s.after.is_empty())
            {
                return Ok(None);
            }
            Bindings::between(local, pc, next.address)
        } else if local.is_none_or(|p| p.register_steps.contains(&pc)) {
            // BlockFlow handles any subsequent reentry into a named block.
            Bindings::default()
        } else {
            return Ok(None);
        };
        let mut stored = None;
        let (statement, mirrored) = if let Some(copy) = bindings.copy(&insn.assignments) {
            copy
        } else if insn.assignments.len() > 2
            && let Some(arithmetic) = arithmetic::Arithmetic::recover(renderer, insn)
        {
            stored = arithmetic.stored;
            arithmetic.call(renderer, expr, &bindings)?
        } else {
            return Ok(None);
        };
        Ok(Some(Self {
            insn,
            bindings,
            statement,
            mirrored,
            stored,
        }))
    }

    pub fn emit(
        &self,
        notes: &writeback::Notes,
        site: &StepSite,
        test: Option<&comparison::ZeroTest>,
        indent: usize,
        code: &mut String,
    ) -> bool {
        step_header(notes, code, indent, site.address, Some(site.label));
        let tested = self.stored.zip(test.filter(|t| t.producer == site.address));
        if let Some((width, test)) = tested {
            line(code, indent, "{");
            line(
                code,
                indent + 1,
                &format!(
                    "const uint{}_t updated_word = {} /* zero test at {:#x} */",
                    width.bits(),
                    self.statement,
                    test.branch
                ),
            );
            line(
                code,
                indent + 1,
                &format!("nv_pending = updated_word {} 0;", test.operator),
            );
            line(code, indent, "}");
        } else {
            line(code, indent, &self.statement);
        }
        self.bindings
            .restore(self.insn, self.mirrored, indent, code);
        tested.is_some()
    }
}

impl Bindings<'_> {
    fn source(&self, value: &Expr) -> Option<String> {
        match value {
            Expr::Load { address, width } if !address.uses_memory() => Some(format!(
                "nirvana_load(&m, {}, {})",
                self.value(address),
                width.bytes()
            )),
            Expr::Unary(op, input) if matches!(**input, Expr::Load { .. }) => {
                Some(integer::unary_expression(*op, &self.source(input)?))
            }
            _ if !value.uses_memory() => Some(self.value(value)),
            _ => None,
        }
    }

    fn copy(&self, assignments: &[Assignment]) -> Option<(String, Option<Reg>)> {
        match assignments {
            [a] => {
                let Place::Register(dst) = a.destination else {
                    return None;
                };
                let source = self.source(&a.value)?;
                Some((format!("{} = {source};", self.destination(dst)), Some(dst)))
            }
            [capture, write] => {
                let Place::Register(tmp) = capture.destination else {
                    return None;
                };
                if tmp.0 < x86::CF {
                    return None;
                }
                let value = self.source(&capture.value)?;
                let saved = format!("r[{}] = {value}", tmp.0);
                let reads_capture = write.value == Expr::Register(tmp);
                match &write.destination {
                    Place::Register(dst) if dst.0 < x86::CF => {
                        let rhs = if reads_capture {
                            saved
                        } else if let Expr::Unary(UnaryOp::Extract { start: 0, width }, v) =
                            &write.value
                            && **v == Expr::Register(tmp)
                        {
                            if fits(&capture.value, *width) {
                                saved
                            } else {
                                format!("(uint{}_t)({saved})", width.bits())
                            }
                        } else {
                            return None;
                        };
                        Some((format!("{} = {rhs};", self.destination(*dst)), Some(*dst)))
                    }
                    // The captured source must be visible even on a failed
                    // store. C sequences argument evaluation before the call.
                    // The address can neither fault nor read the capture.
                    Place::Memory { address, width }
                        if reads_capture
                            && !address.uses_memory()
                            && address.invalid_register(x86::CF).is_none() =>
                    {
                        let addr = self.value(address);
                        Some((
                            format!("nirvana_store(&m, {addr}, {}, {saved});", width.bytes()),
                            None,
                        ))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

pub(super) fn fits(value: &Expr, dst: Width) -> bool {
    match value {
        Expr::Const(n) => *n <= dst.mask(),
        Expr::Load { width, .. } | Expr::Unary(UnaryOp::Extract { width, .. }, _) => *width <= dst,
        _ => false,
    }
}
