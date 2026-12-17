//! Local scopes for functions that did not admit a complete structured tree.
//! The step labels remain addressable even inside a loop. The only implicit
//! edges are a checked lexical successor or the next step of the same block.
use super::*;
use crate::codegen::goto_layout::loops::{Event, LoopLayout, Transfer};
use crate::control_flow::cfg::BlockId;

struct BlockFlow<'a> {
    function: &'a FunctionPlan,
    loops: Option<&'a LoopLayout>,
    from: BlockId,
    local: Option<&'a Locals>,
}

impl BlockFlow<'_> {
    fn transfer(&self, target: u64) -> Result<Transfer, String> {
        let cfg = self.function.shape.cfg();
        let to = cfg.block_at(target).ok_or("missing module block target")?;
        if let Some(loops) = self.loops {
            return loops
                .transfer(self.from, to)
                .ok_or_else(|| "missing module loop edge".into());
        }
        if self.from.index() + 1 == to.index() {
            Ok(Transfer::Fallthrough)
        } else {
            Ok(Transfer::Goto(to))
        }
    }

    fn action(&self, address: u64, target: u64) -> Result<Option<String>, String> {
        let transfer = self.transfer(target)?;
        if self
            .local
            .is_some_and(|p| p.register_steps.contains(&address) && p.steps.contains_key(&target))
        {
            return Ok(Some(format!("s->pc=UINT64_C({target}); goto nv_resume;")));
        }
        Ok(match transfer {
            Transfer::Fallthrough => None,
            Transfer::Continue => Some("continue;".into()),
            Transfer::Break => Some("break;".into()),
            Transfer::Goto(_) => Some(format!("goto nv_step_{};", self.function.resumes[&target])),
        })
    }

    fn end(&self, expr: &Expressions, indent: usize, code: &mut String) -> Result<(), String> {
        let shape = &self.function.shape;
        let block = shape.cfg().block(self.from);
        let last = &shape.instructions()[block.instructions.end - 1];
        let address = last.address;
        let next = block.end;
        match &last.control {
            Control::Next | Control::Jump(_) => {
                let target = if let Control::Jump(target) = last.control {
                    target
                } else {
                    next
                };
                if let Some(local) = self.local
                    && local.register_steps.contains(&address)
                    && let Some(step) = local.steps.get(&target)
                    && self.transfer(target)? == Transfer::Fallthrough
                {
                    // A computed entry can be one register-only instruction
                    // immediately before a named loop. Reload exactly the
                    // checked bindings here, before the destination label.
                    // Direct reentry at that label still uses the footer.
                    for binding in &step.resume {
                        let name = local_name(binding.local, local.local_count);
                        line(
                            code,
                            indent,
                            &format!("{name} = r[{}];", binding.register.0),
                        );
                    }
                } else if let Some(action) = self.action(address, target)? {
                    line(code, indent, &action);
                }
            }
            Control::Branch { condition, target } => {
                let yes = self.action(address, *target)?;
                let no = self.action(address, next)?;
                // Preserve evaluation even for a degenerate two-way edge.
                let (prefix, suffix) = match (&yes, &no) {
                    (None, None) => ("(void)(", ");".to_string()),
                    (None, Some(other)) => ("if (!(", format!(")) {{ {other} }}")),
                    (Some(first), _) => ("if (", format!(") {{ {first} }}")),
                };
                expr.statement(code, indent, condition, prefix, &suffix)
                    .map_err(|e| e.to_string())?;
                if yes.is_some()
                    && let Some(other) = no
                {
                    line(code, indent, &other);
                }
            }
            Control::Return(_) => line(code, indent, "goto nv_exit;"),
        }
        Ok(())
    }
}

impl Renderer<'_> {
    pub(super) fn partial(
        &self,
        function: &FunctionPlan,
        expr: &Expressions,
        local: Option<&Locals>,
        code: &mut String,
    ) -> Result<(), String> {
        let cfg = function.shape.cfg();
        let layout = LoopLayout::for_steps(&function.shape);
        let flat;
        let events = if let Some(layout) = &layout {
            layout.events()
        } else {
            flat = cfg
                .blocks()
                .iter()
                .map(|b| Event::Block(b.id))
                .collect::<Vec<_>>();
            &flat
        };
        let mut indent = 1;
        for event in events {
            match *event {
                Event::Open(_) => {
                    line(code, indent, "for (;;) {");
                    indent += 1;
                }
                Event::Close(_) => {
                    indent -= 1;
                    line(code, indent, "}");
                }
                Event::Block(from) => {
                    let block = cfg.block(from);
                    for site in &function.sites[block.instructions.clone()] {
                        self.step(site.address, site.label, expr, local, indent, code)?;
                    }
                    BlockFlow {
                        function,
                        loops: layout.as_ref(),
                        from,
                        local,
                    }
                    .end(expr, indent, code)?;
                }
            }
        }
        Ok(())
    }
}
