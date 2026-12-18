//! Local scopes for functions that did not admit a complete structured tree.
//! The step labels remain addressable even inside a loop. The only implicit
//! edges are a checked lexical successor or the next step of the same block.
use super::*;
use crate::codegen::goto_layout::loops::{Event, LoopLayout, Transfer};
use crate::control_flow::cfg::BlockId;

struct BlockFlow<'a> {
    notes: &'a writeback::Notes,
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
            Transfer::Goto(_) => Some(format!(
                "goto nv_step_{}{};",
                self.function.resumes[&target],
                self.notes.suffix(target)
            )),
        })
    }

    fn end(
        &self,
        pending_inverted: Option<bool>,
        expr: &Expressions,
        indent: usize,
        code: &mut String,
    ) -> Result<(), String> {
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
                if let Some(inverted) = pending_inverted {
                    // Consume once, before either transfer. Suspension before
                    // the branch discards the pending result with its frame.
                    line(code, indent, "{");
                    let prefix = if inverted {
                        "int const take = nv_pending < 0 ? !("
                    } else {
                        "int const take = nv_pending < 0 ? !!("
                    };
                    expr.statement(code, indent + 1, condition, prefix, ") : nv_pending;")
                        .map_err(|e| e.to_string())?;
                    line(code, indent + 1, "nv_pending = -1;");
                    let action = yes
                        .as_ref()
                        .or(no.as_ref())
                        .ok_or("missing comparison edge")?;
                    line(code, indent + 1, &format!("if (take) {{ {action} }}"));
                    line(code, indent, "}");
                } else {
                    // Preserve evaluation even for a degenerate two-way edge.
                    let (prefix, suffix) = match (&yes, &no) {
                        (None, None) => ("(void)(", ");".to_string()),
                        (None, Some(other)) => ("if (!(", format!(")) {{ {other} }}")),
                        (Some(first), _) => ("if (", format!(") {{ {first} }}")),
                    };
                    expr.statement(code, indent, condition, prefix, &suffix)
                        .map_err(|e| e.to_string())?;
                }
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
        &mut self,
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
        let roles = refill::recover(self, function, events);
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
                    let flow = BlockFlow {
                        notes: self.notes,
                        function,
                        loops: layout.as_ref(),
                        from,
                        local,
                    };
                    let sites = &function.sites[block.instructions.clone()];
                    let last = &function.shape.instructions()[block.instructions.end - 1];
                    let inverted = if let Control::Branch { target, .. } = last.control {
                        let invert = flow.action(last.address, target)?.is_none();
                        if invert && flow.action(last.address, block.end)?.is_none() {
                            None
                        } else {
                            Some(invert)
                        }
                    } else {
                        None
                    };
                    let pair =
                        inverted.and_then(|invert| comparison::Pair::recover(self, sites, invert));
                    let test = inverted
                        .filter(|_| pair.is_none())
                        .and_then(|invert| comparison::ZeroTest::recover(self, sites, invert));
                    let mut pending = pair.as_ref().map(|p| p.inverted);
                    for (index, site) in sites.iter().enumerate() {
                        if let Some(pair) = &pair
                            && site.address == pair.producer.address
                        {
                            pair.emit(self, expr, local, roles.get(&site.address), indent, code)?;
                        } else if let Some(step) = straight::Step::recover(
                            self,
                            expr,
                            local,
                            site.address,
                            sites.get(index + 1),
                        )? {
                            if step.emit(self.notes, site, test.as_ref(), indent, code) {
                                pending = inverted;
                            }
                        } else {
                            self.step(site.address, site.label, expr, local, indent, code)?;
                        }
                    }
                    flow.end(pending, expr, indent, code)?;
                }
            }
        }
        Ok(())
    }
}
