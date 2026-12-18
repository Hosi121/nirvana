//! Keep the ordered flag effects in a shared helper. Only the sequential
//! path can use the source operand. Direct entry at Jcc observes raw flags.
use super::*;
use crate::binary::x86::{self, Comparison, ComparisonRhs};
use crate::codegen::module_outline::StepSite;
use crate::model::ir::{IrInstruction, Place, Width};

pub(super) struct Pair<'a> {
    pub producer: &'a StepSite,
    pub branch: &'a StepSite,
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
        let test = c.rhs == ComparisonRhs::SelfTest;
        let bits = c.width.bits();
        let helper = format!("nv_{}{bits}", if test { "test" } else { "cmp" });
        if renderer.flag_helpers.insert((c.width, test)) {
            // The lifter checked the full effects. Only the first two
            // assignments depend on the operands, which are passed by value.
            let args = if test {
                String::new()
            } else {
                format!(", uint{bits}_t rhs")
            };
            writeln!(
                renderer.helpers,
                "\nstatic inline void {helper}(uint64_t *r, uint{bits}_t lhs{args}) {{"
            )
            .unwrap();
            for (a, value) in self
                .effects
                .assignments
                .iter()
                .zip(["lhs", if test { "lhs" } else { "rhs" }])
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
        let bindings = operands::Bindings::between(local, address, self.branch.address);
        let operand = bindings.input(c.register);
        let compare = |input: &str| {
            if c.signed {
                format!("nirvana_signed{bits}({input})")
            } else if c.width == Width::U64 {
                input.to_owned()
            } else {
                format!("(uint{bits}_t){input}")
            }
        };
        let mut lhs = compare(&operand);
        let (mut rhs, args) = match c.rhs {
            ComparisonRhs::SelfTest => ("0".to_owned(), operand),
            ComparisonRhs::Register(r) => {
                let other = bindings.input(r);
                (compare(&other), format!("{operand}, {other}"))
            }
            ComparisonRhs::Immediate(n) => {
                let literal = match n {
                    n if c.width == Width::U8 && !c.signed && (n as u8).is_ascii_alphanumeric() => {
                        format!("'{}'", n as u8 as char)
                    }
                    n if n > i32::MAX as u64 => format!("UINT64_C({n})"),
                    n => n.to_string(),
                };
                let args = format!("{operand}, {literal}");
                (literal, args)
            }
        };
        step_header(
            renderer.notes,
            code,
            indent,
            address,
            Some(self.producer.label),
        );
        let outer = indent;
        let indent = if let Some(role) = role {
            let input = if role.register == c.register {
                &mut lhs
            } else if c.rhs == ComparisonRhs::Register(role.register) {
                &mut rhs
            } else {
                return Err("refill role does not identify a comparison input".into());
            };
            let ty = if c.signed { "int32_t" } else { "uint32_t" };
            line(code, indent, "{");
            line(
                code,
                indent + 1,
                &format!("const {ty} {} = {input}; {}", role.name, role.evidence()),
            );
            *input = role.name.to_string();
            indent + 1
        } else {
            indent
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
        line(code, indent, &format!("{helper}(r, {args});"));

        bindings.restore(self.effects, None, indent, code);
        Ok(())
    }
}

/// A branch on the zero flag can be several stores away from the producer.
/// Capture the result where it was computed, before a later store can alias
/// it. The branch still reads its own raw flags on direct or interior entry.
pub(super) struct ZeroTest {
    pub producer: u64,
    pub branch: u64,
    pub operator: &'static str,
}

impl ZeroTest {
    pub fn recover(renderer: &Renderer<'_>, sites: &[StepSite], inverted: bool) -> Option<Self> {
        use crate::model::ir::{BinaryOp, Reg};
        let (last, before) = sites.split_last()?;
        let Instruction::Core(branch) = renderer.instructions[&last.address] else {
            return None;
        };
        let Control::Branch { condition, .. } = &branch.control else {
            return None;
        };
        if !branch.assignments.is_empty() {
            return None;
        }
        let zero = Reg(x86::ZF);
        let equal = if *condition == Expr::Register(zero) {
            true
        } else if *condition == Expr::binary(BinaryOp::Xor, Expr::Register(zero), Expr::Const(1)) {
            false
        } else {
            return None;
        };
        for site in before.iter().rev().take(9) {
            let Instruction::Core(i) = renderer.instructions[&site.address] else {
                return None;
            };
            if i.control != Control::Next {
                return None;
            }
            if i.assignments
                .iter()
                .any(|a| a.destination == Place::Register(zero))
            {
                return Some(Self {
                    producer: site.address,
                    branch: last.address,
                    operator: if equal != inverted { "==" } else { "!=" },
                });
            }
        }
        None
    }
}
