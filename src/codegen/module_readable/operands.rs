//! A compact step reads the same locals as normal entry and updates the
//! canonical registers. The *next* instruction may still use any live local.
use super::*;
use crate::binary::x86::{self, Operation};
use crate::dataflow::module_local_plan::Binding;
use crate::model::ir::{BinaryOp, IrInstruction, Place, Reg, UnaryOp};

/// The image may be unrelated to an externally constructed module. Never
/// interpret the bytes as a replacement for the actual executable effects.
pub(super) fn operation(module: &Module, insn: &Instruction) -> Option<Operation> {
    let Instruction::Core(core) = insn else {
        return None;
    };
    let image = &module.image;
    let offset = image.memory_offset(core.address, core.size as usize)?;
    let decoded = x86::decode_at(image.memory.get(offset..)?, core.address).ok()?;
    (x86::lift_instruction(decoded).ok()? == *core).then_some(decoded.operation)
}

#[derive(Default)]
pub(super) struct Bindings<'a> {
    count: usize,
    before: &'a [Binding],
    after: &'a [Binding],
}

impl<'a> Bindings<'a> {
    pub fn between(local: Option<&'a Locals>, pc: u64, next: u64) -> Self {
        let at = |pc| {
            local
                .and_then(|p| p.steps.get(&pc))
                .map_or(&[][..], |s| s.resume.as_slice())
        };
        Self {
            count: local.map_or(0, |p| p.local_count),
            before: at(pc),
            after: at(next),
        }
    }

    pub fn input(&self, reg: Reg) -> String {
        self.before.iter().find(|b| b.register == reg).map_or_else(
            || format!("r[{}]", reg.0),
            |b| local_name(b.local, self.count),
        )
    }

    pub fn value(&self, expr: &Expr) -> String {
        if let Expr::Const(n) = expr
            && *n <= i32::MAX as u64
        {
            return n.to_string();
        }
        if let Expr::Unary(UnaryOp::Extract { start: 0, width }, value) = expr {
            match &**value {
                Expr::Register(reg) => {
                    return format!("(uint{}_t){}", width.bits(), self.input(*reg));
                }
                Expr::Const(n) => return self.value(&Expr::Const(n & width.mask())),
                _ => {}
            }
        }
        if let Expr::Binary(BinaryOp::And, value, mask) = expr
            && let Expr::Const(mask) = **mask
        {
            match &**value {
                Expr::Const(n) => return self.value(&Expr::Const(n & mask)),
                Expr::Unary(UnaryOp::Extract { start: 0, width }, inner)
                    if mask <= width.mask() && mask <= i32::MAX as u64 =>
                {
                    if let Expr::Register(reg) = **inner {
                        return format!("{} & {mask}", self.input(reg));
                    }
                }
                _ => {}
            }
        }
        // Base registers are unsigned words, so +/- a displacement has the
        // same wrapping behaviour as adding the full unsigned bit pattern.
        if let Expr::Binary(BinaryOp::Add, lhs, rhs) = expr
            && let (Expr::Const(d), Expr::Register(base)) = (&**lhs, &**rhs)
        {
            let base = self.input(*base);
            let d = *d as i64;
            if d == 0 {
                return base;
            }
            if d.unsigned_abs() <= i32::MAX as u64 {
                let op = if d < 0 { "-" } else { "+" };
                return format!("{base} {op} {}", d.unsigned_abs());
            }
        }
        crate::codegen::emit::compact_expression(expr, |reg| self.input(reg))
    }

    /// A definition can be mirrored with one assignment when the destination
    /// has a live local on the next instruction's entry.
    pub fn destination(&self, reg: Reg) -> String {
        let dst = format!("r[{}]", reg.0);
        match self.after.iter().find(|b| b.register == reg) {
            Some(b) => format!("{} = {dst}", local_name(b.local, self.count)),
            None => dst,
        }
    }

    pub fn restore(
        &self,
        effects: &IrInstruction,
        mirrored: Option<Reg>,
        indent: usize,
        code: &mut String,
    ) {
        let mirrored = mirrored.and_then(|reg| self.after.iter().find(|b| b.register == reg));
        for b in self.after {
            let unchanged = self.before.contains(b)
                && !effects
                    .assignments
                    .iter()
                    .any(|a| a.destination == Place::Register(b.register));
            if !unchanged && Some(b) != mirrored {
                let name = local_name(b.local, self.count);
                line(code, indent, &format!("{name} = r[{}];", b.register.0));
            }
        }
    }
}
