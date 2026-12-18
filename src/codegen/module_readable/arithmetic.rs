//! Share the ordered machine effects of arithmetic, including observable
//! scratch registers. Only pure inputs become arguments. For a read-modify-
//! write the address snapshot, load, store and flag suffix stay in the helper.
use super::*;
use crate::binary::x86::{self, Alu, Operand, Operation, Shift};
use crate::model::ir::{Assignment, BinaryOp, IrInstruction, Place, Reg, Width};

#[derive(PartialEq, Eq)]
pub(super) struct Template<'a> {
    first: Reg,
    load: &'a [Assignment],
    second: Reg,
    effects: &'a [Assignment],
    result: Option<&'a Expr>,
}

impl Template<'_> {
    fn define(&self, name: &str, expr: &Expressions, code: &mut String) -> Result<(), String> {
        let ty = if self.result.is_some() {
            "uint64_t"
        } else {
            "void"
        };
        let args = if self.load.is_empty() {
            "uint64_t lhs"
        } else {
            "struct nirvana_memory m, uint64_t address"
        };
        let first = if self.load.is_empty() {
            "lhs"
        } else {
            "address"
        };
        writeln!(
            code,
            "\nstatic inline {ty} {name}(uint64_t *r, {args}, uint64_t rhs) {{"
        )
        .unwrap();
        writeln!(code, "    r[{}] = {first};", self.first.0).unwrap();
        expr.assignments(code, 1, self.load)
            .map_err(|e| e.to_string())?;
        writeln!(code, "    r[{}] = rhs;", self.second.0).unwrap();
        expr.assignments(code, 1, self.effects)
            .map_err(|e| e.to_string())?;
        if let Some(result) = self.result {
            expr.statement(code, 1, result, "return ", ";")
                .map_err(|e| e.to_string())?;
        }
        code.push_str("}\n");
        Ok(())
    }
}

fn operation(op: Operation) -> Option<(&'static str, Operand, bool)> {
    let (name, dst, write) = match op {
        Operation::Alu {
            kind, destination, ..
        } => (
            match kind {
                Alu::Add => "add",
                Alu::Adc => "adc",
                Alu::Sub => "sub",
                Alu::Sbb => "sbb",
                Alu::And => "and",
                Alu::Or => "or",
                Alu::Xor => "xor",
                Alu::Cmp => "compare",
                Alu::Test => "test_bits",
            },
            destination,
            !matches!(kind, Alu::Cmp | Alu::Test),
        ),
        Operation::Shift {
            kind, destination, ..
        } => (
            match kind {
                Shift::Left => "shl",
                Shift::Right => "shr",
                Shift::ArithmeticRight => "sar",
            },
            destination,
            true,
        ),
        _ => return None,
    };
    Some((name, dst, write))
}

pub(super) struct Arithmetic<'a> {
    name: String,
    template: Template<'a>,
    first: &'a Expr,
    second: &'a Expr,
    destination: Option<Reg>,
    pub stored: Option<Width>,
}

impl<'a> Arithmetic<'a> {
    pub fn recover(renderer: &Renderer<'a>, i: &'a IrInstruction) -> Option<Self> {
        let insn = renderer.instructions[&i.address];
        let (name, dst, write) = operation(operands::operation(renderer.module, insn)?)?;
        let width = dst.width()?;
        let memory = matches!(dst, Operand::Memory { .. });
        let (first, tail) = i.assignments.split_first()?;
        let (load, tail) = tail.split_at_checked(usize::from(memory))?;
        let (second, tail) = tail.split_first()?;
        let (Place::Register(a), Place::Register(b)) = (&first.destination, &second.destination)
        else {
            return None;
        };
        // Arguments are evaluated before entering the helper, in either
        // order. No load, check, or read of a modified scratch is allowed.
        if [first, second]
            .iter()
            .any(|arg| arg.value.uses_memory() || arg.value.invalid_register(x86::CF).is_some())
            || a.0 < x86::CF
            || load
                .iter()
                .any(|a| !matches!(a.destination, Place::Register(r) if r.0 >= x86::CF))
        {
            return None;
        }
        let stored = if write && memory {
            stored_word(tail)
        } else {
            None
        };
        let (effects, result, destination) = if write && !memory {
            // A partial-register insert also reads the previous destination.
            // Keep those writes on the normal path.
            if !matches!(width, Width::U32 | Width::U64) {
                return None;
            }
            let (out, effects) = tail.split_last()?;
            let Place::Register(reg) = out.destination else {
                return None;
            };
            (effects, Some(&out.value), Some(reg))
        } else {
            (tail, stored.map(|(value, _)| value), None)
        };
        let suffix = if memory { "_mem" } else { "" };
        let name = format!("nv_{name}{suffix}{}", width.bits());
        let template = Template {
            first: *a,
            load,
            second: *b,
            effects,
            result,
        };
        // A mnemonic is a display name, never a proof of identical effects.
        if renderer
            .arithmetic
            .get(&name)
            .is_some_and(|t| *t != template)
        {
            return None;
        }
        Some(Self {
            name,
            template,
            first: &first.value,
            second: &second.value,
            destination,
            stored: stored.map(|(_, width)| width),
        })
    }

    pub fn call(
        self,
        renderer: &mut Renderer<'a>,
        expr: &Expressions,
        bindings: &operands::Bindings<'_>,
    ) -> Result<(String, Option<Reg>), String> {
        let memory = if self.template.load.is_empty() {
            ""
        } else {
            "m, "
        };
        if !renderer.arithmetic.contains_key(&self.name) {
            self.template
                .define(&self.name, expr, &mut renderer.helpers)?;
            renderer.arithmetic.insert(self.name.clone(), self.template);
        }
        let prefix = self.destination.map_or(String::new(), |reg| {
            format!("{} = ", bindings.destination(reg))
        });
        let first = bindings.value(self.first);
        let second = bindings.value(self.second);
        Ok((
            format!("{prefix}{}(r, {memory}{first}, {second});", self.name),
            self.destination,
        ))
    }
}

// Return the exact stored word only if the final ZF tests that same value.
// A shift with count zero, for example, can retain an earlier ZF.
fn stored_word(tail: &[Assignment]) -> Option<(&Expr, Width)> {
    let store = tail
        .iter()
        .position(|a| matches!(a.destination, Place::Memory { .. }))?;
    let Place::Memory { width, .. } = tail[store].destination else {
        return None;
    };
    let result = &tail[store].value;
    let Expr::Register(reg) = *result else {
        return None;
    };
    let definition = tail[..store]
        .iter()
        .rev()
        .find(|a| a.destination == Place::Register(reg))?;
    let suffix = &tail[store + 1..];
    if !straight::fits(&definition.value, width) && width != Width::U64
        || suffix.iter().any(|a| a.destination == Place::Register(reg))
    {
        return None;
    }
    let flag = suffix
        .iter()
        .rev()
        .find(|a| a.destination == Place::Register(Reg(x86::ZF)))?;
    (flag.value == Expr::binary(BinaryOp::Eq, result.clone(), Expr::Const(0)))
        .then_some((result, width))
}
