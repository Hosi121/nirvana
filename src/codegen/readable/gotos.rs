//! Readable fallback rendering with checked natural-loop scopes and local gotos.
use super::*;
use crate::codegen::goto_layout::loops::{Event, LoopLayout, Transfer};
use crate::control_flow::cfg::BlockId;

mod guards;
mod order;
use order::Order;
mod outline;
mod table;

#[derive(Default)]
pub(super) struct Labels {
    names: BTreeMap<BlockId, String>,
    cases: BTreeMap<(usize, u64), (u64, usize)>,
}

impl Labels {
    pub(super) fn initial_states(&mut self, selector: Reg, first: u64, targets: &[u64]) {
        // Shared targets have no unique state. Do not choose one
        // arbitrarily, including when there are three or more copies.
        let mut seen = BTreeSet::new();
        for (slot, &target) in targets.iter().enumerate() {
            let key = (selector.0, target);
            if seen.insert(target) {
                self.cases.insert(key, (first + slot as u64, slot));
            } else {
                self.cases.remove(&key);
            }
        }
    }
    pub(super) fn note(&self, selector: Reg, key: u64) -> String {
        self.cases
            .get(&(selector.0, key))
            .map(|(state, slot)| format!(" /* initial state {state}, slot {slot} */"))
            .unwrap_or_default()
    }

    pub fn insert(&mut self, id: BlockId, name: String) {
        self.names.entry(id).or_insert(name);
    }
    pub(super) fn name(&self, id: BlockId) -> String {
        self.names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| id.to_string())
    }
    fn statement(&self, transfer: Transfer) -> Option<String> {
        match transfer {
            Transfer::Fallthrough => None,
            Transfer::Continue => Some("continue;".into()),
            Transfer::Break => Some("break;".into()),
            Transfer::Goto(target) => Some(format!("goto {};", self.name(target))),
        }
    }
}

// One private block between the condition and this exact loop's back
// edge can be entered by guarding it instead of skipping it with continue.
fn tail_guard(
    next: &[Event],
    labels: &BTreeSet<BlockId>,
    taken: Transfer,
    other: Transfer,
) -> Option<bool> {
    let [Event::Block(body), Event::Close(_), ..] = next else {
        return None;
    };
    if labels.contains(body) {
        return None;
    }
    match (taken, other) {
        (Transfer::Continue, Transfer::Fallthrough) => Some(true),
        (Transfer::Fallthrough, Transfer::Continue) => Some(false),
        _ => None,
    }
}

impl Printer<'_> {
    fn header_guard(
        &self,
        program: &Program,
        plan: &LoopLayout,
        header: BlockId,
        at: &impl Fn(u64) -> BlockId,
    ) -> Result<Option<String>, SequenceError> {
        let block = program.cfg().block(header);
        let steps = &program.instructions()[block.instructions.clone()];
        if steps.iter().any(|i| !i.assignments.is_empty()) {
            return Ok(None);
        }
        let last = steps.last().expect("non-empty basic block");
        let Control::Branch { condition, target } = &last.control else {
            return Ok(None);
        };
        let taken = plan.transfer(header, at(*target));
        let other = plan.transfer(header, at(last.address + u64::from(last.size)));
        let invert = match (taken, other) {
            (Some(Transfer::Break), Some(Transfer::Fallthrough)) => true,
            (Some(Transfer::Fallthrough), Some(Transfer::Break)) => false,
            _ => return Ok(None),
        };
        if needs_sequence(condition) {
            return Ok(None);
        }
        let mut prelude = String::new();
        let guard = self.branch_guard(&mut prelude, 1, condition, invert)?;
        Ok(prelude.is_empty().then_some(guard))
    }

    fn exit_value(
        &self,
        code: &mut String,
        indent: usize,
        address: u64,
        value: &Expr,
        returns: Option<&BTreeSet<u64>>,
    ) -> Result<(), SequenceError> {
        if returns.is_some_and(|sites| sites.contains(&address)) {
            let prefix = format!(
                "return (struct nirvana_result){{.pc = UINT64_C({:#x}), .returned = 1, .rax = ",
                address
            );
            self.value_statement(code, indent, value, None, &prefix, "};")?;
        } else {
            self.return_pc_or_value(code, indent, value, returns.is_some())?;
        }
        Ok(())
    }

    pub(super) fn gotos(
        &self,
        code: &mut String,
        program: &Program,
        returns: Option<&BTreeSet<u64>>,
        names: &Labels,
        locations: bool,
    ) -> Result<sites::Sites, SequenceError> {
        let order = Order::new(program, self.region);
        if order.needs_jump {
            line(code, 1, &format!("goto {};", names.name(order.entry)));
        }
        let choices = if self.region {
            table::recover(
                program,
                &order.events,
                order.entry,
                &|id| order.targets(id),
                &|from, to| order.transfer(from, to),
            )
        } else {
            None
        };
        let retry = choices
            .as_ref()
            .and_then(|c| c.alternative.as_ref())
            .filter(|_| self.compact_memory && code.len() <= c_tokens::MAX_BYTES)
            .map(|other| (other, code.clone()));
        let (shared, mut lines) = self.render_order(
            code,
            &order,
            returns,
            names,
            choices.as_ref().map(|c| &c.primary),
            locations,
        )?;
        // Only a complete loop replaced by a helper call can expose its
        // switch break. Compare final renderings, including shared helpers.
        if shared
            && let Some((other, mut candidate)) = retry
            && let Ok((true, other_lines)) = self.render_order(
                &mut candidate,
                &order,
                returns,
                names,
                Some(other),
                locations,
            )
            && candidate.len() <= code.len()
            && candidate.matches("goto ").count() < code.matches("goto ").count()
        {
            *code = candidate;
            lines = other_lines;
        }
        Ok(lines)
    }

    fn render_order(
        &self,
        code: &mut String,
        order: &Order<'_>,
        returns: Option<&BTreeSet<u64>>,
        names: &Labels,
        switch: Option<&table::Switch>,
        locations: bool,
    ) -> Result<(bool, sites::Sites), SequenceError> {
        let mut marks = sites::Marks::new(locations);
        let program = order.program;
        let cfg = program.cfg();
        let block_at = |pc| order.block_at(pc);
        let loops = order.loops.as_ref();
        let events = switch.map_or(&order.events, |plan| &plan.events);
        let transfer = |from, to| {
            switch
                .and_then(|s| s.exits.get(&(from, to)).copied())
                .unwrap_or_else(|| order.transfer(from, to))
        };
        // A switch break may have replaced a goto or vice versa. Only
        // the final syntax can establish sole ownership of a detached arm.
        let mut incoming = BTreeMap::new();
        for &event in events {
            if let Event::Block(src) = event {
                for dst in order.targets(src) {
                    if let Transfer::Goto(label) = transfer(src, dst) {
                        *incoming.entry(label).or_default() += 1;
                    }
                }
            }
        }
        if let Some(plan) = switch {
            for &(_, dst) in &plan.jumps {
                *incoming.entry(dst).or_default() += 1;
            }
        }
        let mut labels = incoming.keys().copied().collect::<BTreeSet<_>>();
        if order.needs_jump {
            labels.insert(order.entry);
        }
        let guards = if self.region && events.len() <= 4096 {
            guards::Layout {
                events,
                entry: order.entry,
                switch,
                incoming: &incoming,
                labels: &labels,
            }
            .guards(program, &|id| order.targets(id), &transfer)
        } else {
            guards::Guards::default()
        };
        // Other branches can still enter a shared join. The guard
        // accounts for its own jumps only.
        labels.retain(|id| !guards.unreferenced.contains(id));
        let last_pc = |id| program.instructions()[cfg.block(id).instructions.end - 1].address;
        let mut guard_depth = 0usize;
        let mut indent = 1;
        let mut bodies = outline::Bodies::default();
        let mut consumed = None;
        let mut guarded_tail = false;
        for (index, &event) in events.iter().enumerate() {
            marks.set(code, []);
            if let Some(&depth) = guards.end.get(&index) {
                debug_assert_eq!(guard_depth, depth);
                for _ in 0..depth {
                    indent -= 1;
                    line(code, indent, "}");
                }
                guard_depth = 0;
            }
            if let Some(plan) = switch {
                marks.set(code, [plan.dispatch]);
                plan.boundary(self, names, code, &mut indent, index);
                marks.set(code, []);
            }
            let id = match event {
                Event::Open(header) => {
                    // The checked syntax puts the header first in its loop.
                    // A pre-test consumes exactly that block. Keep its label
                    // outside so a direct edge cannot bypass the condition.
                    if self.region
                        && let Some(plan) = loops
                        && let Some(guard) = self.header_guard(program, plan, header, &block_at)?
                    {
                        if labels.contains(&header) {
                            writeln!(code, "{}:;", names.name(header)).unwrap();
                        }
                        marks.set(code, [last_pc(header)]);
                        line(code, indent, &format!("while ({guard}) {{"));
                        bodies.start(header, &events[index + 1..], code.len());
                        consumed = Some(header);
                    } else {
                        line(code, indent, "for (;;) {");
                    }
                    indent += 1;
                    continue;
                }
                Event::Close(header) => {
                    if guarded_tail {
                        guarded_tail = false;
                        indent -= 1;
                        line(code, indent, "}");
                    }
                    bodies.end(header, code.len());
                    indent -= 1;
                    line(code, indent, "}");
                    continue;
                }
                Event::Block(id) => id,
            };
            if let Some(header) = consumed.take() {
                debug_assert_eq!(id, header);
                continue;
            }
            if guards.hidden.contains(&id) {
                continue;
            }
            let block = cfg.block(id);
            if labels.contains(&id) {
                // A header can have no emitted assignment or transfer. The null
                // statement also makes a label before a closing brace valid C11.
                if loops.is_some() {
                    writeln!(code, "{}:;", names.name(id)).unwrap();
                } else {
                    writeln!(code, "{}:", names.name(id)).unwrap();
                }
            }
            for instruction in &program.instructions()[block.instructions.clone()] {
                marks.set(code, [instruction.address]);
                self.assignments(code, indent, instruction.address, &instruction.assignments)?;
            }
            let i = &program.instructions()[block.instructions.end - 1];
            marks.set(code, [i.address]);
            match &i.control {
                Control::Next | Control::Jump(_) => {
                    let target = match i.control {
                        Control::Jump(address) => block_at(address),
                        _ => block_at(i.address + u64::from(i.size)),
                    };
                    if let Some(text) = names.statement(transfer(id, target)) {
                        line(code, indent, &text);
                    }
                }
                Control::Branch { condition, target } => {
                    let taken = block_at(*target);
                    let not_taken = block_at(i.address + u64::from(i.size));
                    if taken == not_taken {
                        self.value_statement(code, indent, condition, None, "(void)(", ");")?;
                        if let Some(text) = names.statement(transfer(id, taken)) {
                            line(code, indent, &text);
                        }
                        continue;
                    }
                    if let Some(arm) = guards.arms.get(&id) {
                        let guard = self.branch_guard(code, indent, condition, arm.invert)?;
                        line(code, indent, &format!("if ({guard}) {{"));
                        let instructions =
                            &program.instructions()[cfg.block(arm.block).instructions.clone()];
                        for step in instructions {
                            marks.set(code, [step.address]);
                            self.assignments(code, indent + 1, step.address, &step.assignments)?;
                        }
                        let last = instructions.last().expect("nonempty arm");
                        marks.set(code, [last.address]);
                        if let Some(dst) = arm.jump {
                            line(code, indent + 1, &format!("goto {};", names.name(dst)));
                        } else if let Control::Return(value) = &last.control {
                            self.exit_value(code, indent + 1, last.address, value, returns)?;
                        } else {
                            unreachable!()
                        }
                        line(code, indent, "}");
                        continue;
                    }
                    if let Some(test) = guards.start.get(&id) {
                        marks.set(code, test.tests.iter().map(|(id, _)| last_pc(*id)));
                        let guard = test.render(self, program, code, indent)?;
                        if let Some(dst) = test.jump {
                            line(
                                code,
                                indent,
                                &format!("if ({guard}) goto {};", names.name(dst)),
                            );
                        } else {
                            line(code, indent, &format!("if ({guard}) {{"));
                            indent += 1;
                            guard_depth += 1;
                        }
                        continue;
                    }
                    let scoped = needs_sequence(condition);
                    let taken_transfer = transfer(id, taken);
                    if self.region
                        && guard_depth == 0
                        && !scoped
                        && let Some(invert) = tail_guard(
                            &events[index + 1..],
                            &labels,
                            taken_transfer,
                            transfer(id, not_taken),
                        )
                    {
                        let guard = self.branch_guard(code, indent, condition, invert)?;
                        line(code, indent, &format!("if ({guard}) {{"));
                        indent += 1;
                        guarded_tail = true;
                        continue;
                    }
                    if scoped {
                        line(code, indent, "{");
                    }
                    let inner = indent + usize::from(scoped);
                    let invert = taken_transfer == Transfer::Fallthrough;
                    let guard = self.branch_guard(code, inner, condition, invert)?;
                    let first = if invert {
                        transfer(id, not_taken)
                    } else {
                        taken_transfer
                    };
                    let text = names.statement(first).expect("non-fallthrough");
                    line(code, inner, &format!("if ({guard}) {text}"));
                    if !invert && let Some(text) = names.statement(transfer(id, not_taken)) {
                        line(code, inner, &text);
                    }
                    if scoped {
                        line(code, indent, "}");
                    }
                }
                Control::Return(value) => {
                    self.exit_value(code, indent, i.address, value, returns)?;
                }
            }
        }
        marks.set(code, []);
        debug_assert_eq!(guard_depth, 0);
        if let Some(plan) = switch {
            plan.boundary(self, names, code, &mut indent, events.len());
        }
        debug_assert_eq!(indent, 1);
        let mut lines = marks.finish(code);
        if let Some(shared) = bodies.share(self, code, names, switch, &mut lines) {
            *code = shared;
            return Ok((true, lines));
        }
        Ok((false, lines))
    }
}
