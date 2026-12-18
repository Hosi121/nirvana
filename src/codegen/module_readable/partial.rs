//! Local scopes for functions that did not admit a complete structured tree.
//! The step labels remain addressable even inside a loop. The only implicit
//! edges are a checked lexical successor or the next step of the same block.
use super::*;
use crate::codegen::goto_layout::loops::{Event, Transfer};
use crate::control_flow::cfg::BlockId;

mod arms;
use arms::Item;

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
        shared: &selectors::Shared,
        pending: bool,
        arm: Option<bool>,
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
                        if shared.supplies(address, binding) {
                            continue;
                        }
                        let name = &local.names[binding.local];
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
            Control::Branch { condition, .. } if arm.is_some() => {
                if pending {
                    line(code, indent, "if (nv_pending) {");
                } else {
                    let (prefix, suffix) = if arm == Some(true) {
                        ("if (!(", ")) {")
                    } else {
                        ("if (", ") {")
                    };
                    expr.statement(code, indent, condition, prefix, suffix)
                        .map_err(|e| e.to_string())?;
                }
            }
            Control::Branch { condition, target } => {
                let yes = self.action(address, *target)?;
                let no = self.action(address, next)?;
                if pending {
                    let action = yes
                        .as_ref()
                        .or(no.as_ref())
                        .ok_or("missing comparison edge")?;
                    line(code, indent, &format!("if (nv_pending) {{ {action} }}"));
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
        defaults: &BTreeMap<usize, usize>,
        code: &mut String,
    ) -> Result<BTreeMap<u64, String>, String> {
        let cfg = function.shape.cfg();
        let mut rechecks = BTreeMap::new();
        // Direct CFG edges always enter at a block start. A guarded tail
        // may bypass nv_resume at any instruction without named storage.
        // Only specialize the suffix from the last such entry onwards.
        let entries: std::collections::BTreeSet<_> = self
            .tails
            .transfers
            .values()
            .filter(|t| t.function == function.function.address)
            .flat_map(|t| t.cases.keys().copied())
            .filter(|pc| !needs_reload(local, *pc))
            .collect();
        let layout = self.layouts.get(&function.function.address);
        let flat;
        let events = if let Some(layout) = layout {
            layout.events()
        } else {
            flat = cfg
                .blocks()
                .iter()
                .map(|b| Event::Block(b.id))
                .collect::<Vec<_>>();
            &flat
        };
        let roles = &self.roles.comparisons;
        let mut indent = 1;
        let flow = |from| BlockFlow {
            notes: self.notes,
            function,
            loops: layout,
            from,
            local,
        };
        let items = arms::plan(function, events, &flow)?;
        let mut offsets = Vec::with_capacity(items.len() + 1);
        let mut dispatch = selectors::Dispatch {
            cases: Vec::new(),
            shared: selectors::Shared::recover(self, function, local, defaults, |from, target| {
                flow(from).transfer(target) == Ok(Transfer::Fallthrough)
            }),
        };
        for &item in &items {
            offsets.push(code.len());
            match item {
                Item::Loop(_) => {
                    line(code, indent, "for (;;) {");
                    indent += 1;
                }
                Item::EndIf | Item::EndLoop(_) => {
                    indent -= 1;
                    line(code, indent, "}");
                }
                Item::Block(from, arm) => {
                    let block = cfg.block(from);
                    let flow = flow(from);
                    let sites = &function.sites[block.instructions.clone()];
                    let last = &function.shape.instructions()[block.instructions.end - 1];
                    let inverted = if let Some(arm) = arm {
                        Some(arm)
                    } else if let Control::Branch { target, .. } = last.control {
                        let invert = flow.action(last.address, target)?.is_none();
                        if invert && flow.action(last.address, block.end)?.is_none() {
                            None
                        } else {
                            Some(invert)
                        }
                    } else {
                        None
                    };
                    let start = sites
                        .iter()
                        .rposition(|site| entries.contains(&site.address))
                        .unwrap_or(0);
                    let suffix = &sites[start..];
                    let pair =
                        inverted.and_then(|invert| comparison::Pair::recover(self, suffix, invert));
                    let test = inverted
                        .filter(|_| pair.is_none())
                        .and_then(|invert| comparison::ZeroTest::recover(self, suffix, invert));
                    let mut producer = None;
                    for (index, site) in sites.iter().enumerate() {
                        if let Some(pair) = &pair
                            && site.address == pair.producer.address
                        {
                            pair.emit(self, expr, local, roles.get(&site.address), indent, code)?;
                            producer = Some(index);
                        } else if let Some(step) = straight::Step::recover(
                            self,
                            expr,
                            local,
                            site.address,
                            sites.get(index + 1),
                        )? {
                            if step.emit(self.notes, site, test.as_ref(), indent, code) {
                                producer = Some(index);
                            }
                        } else {
                            step_header(self.notes, code, indent, site.address, Some(site.label));
                            self.step_effects(
                                site.address,
                                expr,
                                local,
                                indent,
                                code,
                                Some(&mut dispatch),
                            )?;
                        }
                    }
                    if let Some(index) = producer {
                        // Every sequential entry passes through the producer.
                        // Interior reentry instead reads the exact Jcc flags
                        // before the remaining steps, which preserve them.
                        let Control::Branch { condition, .. } = &last.control else {
                            return Err("comparison without a branch".into());
                        };
                        let prefix = if inverted == Some(true) {
                            "nv_pending = !("
                        } else {
                            "nv_pending = !!("
                        };
                        let mut seed = String::new();
                        expr.statement(&mut seed, 0, condition, prefix, ");")
                            .map_err(|e| e.to_string())?;
                        for site in &sites[index + 1..] {
                            rechecks.insert(site.address, seed.trim().to_owned());
                        }
                    }
                    flow.end(
                        &dispatch.shared,
                        producer.is_some(),
                        arm,
                        expr,
                        indent,
                        code,
                    )?;
                    if arm.is_some() {
                        indent += 1;
                    }
                }
            }
        }
        dispatch.shared.check()?;
        if indent != 1 {
            return Err("unclosed module condition or loop".into());
        }
        offsets.push(code.len());
        if let Some(placed) = arms::place(function, &flow, &items, &offsets, &dispatch.cases, code)
        {
            code.truncate(offsets[0]);
            code.push_str(&placed);
        }
        Ok(rechecks)
    }
}
