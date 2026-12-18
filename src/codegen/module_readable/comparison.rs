//! Keep the ordered flag effects in a shared helper. Only the sequential
//! path can use the source operand. Direct entry at Jcc observes raw flags.
use super::*;
use crate::binary::x86::{self, Comparison};
use crate::codegen::module_outline::StepSite;
use crate::model::ir::{IrInstruction, Place, Width};

pub(super) struct Pair<'a> {
    pub producer: &'a StepSite,
    pub branch: &'a StepSite,
    pub inverted: bool,
    comparison: Comparison,
    effects: &'a IrInstruction,
}

impl<'a> Pair<'a> {
    pub fn recover(renderer: &Renderer<'a>, sites: &'a [StepSite], inverted: bool) -> Option<Self> {
        let [.., producer, branch] = sites else {
            return None;
        };
        let Instruction::Core(effects) = renderer.instructions[&producer.address] else {
            return None;
        };
        let Instruction::Core(jump) = renderer.instructions[&branch.address] else {
            return None;
        };
        // The specialized producer must not skip a selector snapshot.
        if renderer.keys.at(producer.address).next().is_some() {
            return None;
        }
        let comparison = x86::comparison(effects, jump, inverted)?;
        Some(Self {
            producer,
            branch,
            inverted,
            comparison,
            effects,
        })
    }

    pub fn emit(
        &self,
        renderer: &mut Renderer<'_>,
        expr: &Expressions,
        local: Option<&Locals>,
        role: Option<&refill::Role>,
        indent: usize,
        code: &mut String,
    ) -> Result<(), String> {
        let c = &self.comparison;
        let bits = c.width.bits();
        let helper = format!("nv_{}{bits}", if c.test { "test" } else { "cmp" });
        if renderer.flag_helpers.insert((c.width, c.test)) {
            // The lifter checked the full effects. Only the first two
            // assignments depend on the operands, which are passed by value.
            let args = if c.test { "" } else { ", uint64_t rhs" };
            writeln!(
                renderer.helpers,
                "\nstatic inline void {helper}(uint64_t *r, uint{bits}_t lhs{args}) {{"
            )
            .unwrap();
            for (a, value) in self
                .effects
                .assignments
                .iter()
                .zip(["lhs", if c.test { "lhs" } else { "rhs" }])
            {
                let Place::Register(reg) = a.destination else {
                    unreachable!()
                };
                writeln!(renderer.helpers, "    r[{}] = {value};", reg.0).unwrap();
            }
            expr.assignments(&mut renderer.helpers, 1, &self.effects.assignments[2..])
                .map_err(|e| e.to_string())?;
            renderer.helpers.push_str("}\n");
        }
        let address = self.producer.address;
        let named = local.filter(|p| p.steps.contains_key(&address));
        let operand = named
            .and_then(|p| {
                p.steps[&address]
                    .resume
                    .iter()
                    .find(|b| b.register == c.register)
                    .map(|b| local_name(b.local, p.local_count))
            })
            .unwrap_or_else(|| format!("r[{}]", c.register.0));
        let lhs = if c.signed {
            format!("nirvana_signed{bits}({operand})")
        } else if c.width == Width::U64 {
            operand.clone()
        } else {
            format!("(uint{bits}_t){operand}")
        };
        let rhs = match c.immediate {
            n if c.width == Width::U8 && !c.signed && (n as u8).is_ascii_alphanumeric() => {
                format!("'{}'", n as u8 as char)
            }
            n if n > i32::MAX as u64 => format!("UINT64_C({n})"),
            n => n.to_string(),
        };
        step_header(renderer.notes, code, indent, address, self.producer.label);
        let outer = indent;
        let (lhs, indent) = if let Some(role) = role {
            let ty = if c.signed { "int32_t" } else { "uint32_t" };
            line(code, indent, "{");
            line(
                code,
                indent + 1,
                &format!("const {ty} {} = {lhs}; {}", role.name, role.evidence()),
            );
            (role.name.to_string(), indent + 1)
        } else {
            (lhs, indent)
        };
        line(
            code,
            indent,
            &format!("nv_pending = {lhs} {} {rhs};", c.operator),
        );
        if role.is_some() {
            line(code, outer, "}");
        }
        let indent = outer;
        let args = if c.test {
            operand
        } else {
            format!("{operand}, {rhs}")
        };
        line(code, indent, &format!("{helper}(r, {args});"));

        // This is an ordinary same-block edge. Existing bindings for
        // unchanged registers survive the helper. Restore new live values
        // from the same canonical locations as direct entry at the jump.
        if let Some(p) = local
            && let Some(jump) = p.steps.get(&self.branch.address)
        {
            for b in &jump.resume {
                if named.is_some_and(|p| p.steps[&address].resume.contains(b))
                    && !self
                        .effects
                        .assignments
                        .iter()
                        .any(|a| a.destination == Place::Register(b.register))
                {
                    continue;
                }
                let name = local_name(b.local, p.local_count);
                line(code, indent, &format!("{name} = r[{}];", b.register.0));
            }
        }
        Ok(())
    }
}
