//! Expose the effective count of total 64-bit shifts for value numbering.
//!
//! This view retains the evaluation of every nonconstant operand in its original
//! order. Only the low six bits of a shift's right operand affect the result.
//! The independent correspondence check permits that identity only in a count
//! position, leaving ordinary values, effects and instruction boundaries exact.
use super::*;
use crate::model::ir::{BinaryOp as B, UnaryOp as U};

fn shift(op: B) -> bool {
    matches!(op, B::Shl | B::Shr | B::AShr)
}

fn peel<'a>(mut value: &'a Expr, work: &mut Work) -> Option<&'a Expr> {
    loop {
        work.spend(1)?;
        value = match value {
            Expr::Unary(U::Extract { start: 0, .. } | U::SignExtend(_), inner) => inner,
            Expr::Binary(B::And, a, b) => match (&**a, &**b) {
                (Expr::Const(n), other) | (other, Expr::Const(n)) if n & 63 == 63 => other,
                _ => return Some(value),
            },
            _ => return Some(value),
        };
    }
}

fn expression(value: &Expr, work: &mut Work) -> Option<Expr> {
    work.spend(1)?;
    if projection::protected(value) {
        return Some(value.clone());
    }
    Some(match value {
        Expr::Const(_) | Expr::Register(_) => value.clone(),
        Expr::Unary(op, a) => Expr::unary(*op, expression(a, work)?),
        Expr::Binary(op, a, b) => {
            let a = expression(a, work)?;
            let b = expression(b, work)?;
            let b = if shift(*op) && !matches!(b, Expr::Const(_)) {
                let inner = peel(&b, work)?;
                Expr::binary(B::And, inner.clone(), Expr::Const(63))
            } else {
                b
            };
            Expr::binary(*op, a, b)
        }
        Expr::Load { address, width } => Expr::load(expression(address, work)?, *width),
        Expr::CheckMemory { address, check } => {
            Expr::check_memory(expression(address, work)?, *check)
        }
        Expr::Select {
            condition,
            taken,
            not_taken,
        } => Expr::select(
            expression(condition, work)?,
            expression(taken, work)?,
            expression(not_taken, work)?,
        ),
    })
}

// This does not regenerate the candidate: metadata and ordinary children must
// match, while a shift count is compared modulo 64 on both sides.
fn corresponds(source: &Expr, target: &Expr, work: &mut Work) -> Option<()> {
    work.spend(1)?;
    match (source, target) {
        (Expr::Const(a), Expr::Const(b)) if a == b => {}
        (Expr::Register(a), Expr::Register(b)) if a == b => {}
        (Expr::Unary(a, x), Expr::Unary(b, y)) if a == b => corresponds(x, y, work)?,
        (Expr::Binary(a, al, ar), Expr::Binary(b, bl, br)) if a == b => {
            corresponds(al, bl, work)?;
            if shift(*a) {
                corresponds(peel(ar, work)?, peel(br, work)?, work)?;
            } else {
                corresponds(ar, br, work)?;
            }
        }
        (
            Expr::Load {
                address: a,
                width: aw,
            },
            Expr::Load {
                address: b,
                width: bw,
            },
        ) if aw == bw => corresponds(a, b, work)?,
        (
            Expr::CheckMemory {
                address: a,
                check: ac,
            },
            Expr::CheckMemory {
                address: b,
                check: bc,
            },
        ) if ac == bc => corresponds(a, b, work)?,
        (
            Expr::Select {
                condition: ac,
                taken: at,
                not_taken: an,
            },
            Expr::Select {
                condition: bc,
                taken: bt,
                not_taken: bn,
            },
        ) => {
            corresponds(ac, bc, work)?;
            corresponds(at, bt, work)?;
            corresponds(an, bn, work)?;
        }
        _ => return None,
    }
    Some(())
}

fn check(source: &Program, view: &Program, work: &mut Work) -> Option<()> {
    if source.register_count() != view.register_count()
        || source.cfg().block(source.cfg().entry()).start
            != view.cfg().block(view.cfg().entry()).start
        || source.instructions().len() != view.instructions().len()
    {
        return None;
    }
    for (a, b) in source.instructions().iter().zip(view.instructions()) {
        work.spend(1)?;
        if a.address != b.address || a.size != b.size || a.assignments.len() != b.assignments.len()
        {
            return None;
        }
        for (a, b) in a.assignments.iter().zip(&b.assignments) {
            match (&a.destination, &b.destination) {
                (Place::Register(a), Place::Register(b)) if a == b => {}
                (
                    Place::Memory {
                        address: a,
                        width: aw,
                    },
                    Place::Memory {
                        address: b,
                        width: bw,
                    },
                ) if aw == bw => corresponds(a, b, work)?,
                _ => return None,
            }
            corresponds(&a.value, &b.value, work)?;
        }
        match (&a.control, &b.control) {
            (
                Control::Branch {
                    condition: a,
                    target: at,
                },
                Control::Branch {
                    condition: b,
                    target: bt,
                },
            ) if at == bt => corresponds(a, b, work)?,
            (Control::Return(a), Control::Return(b)) => corresponds(a, b, work)?,
            (a, b) if a == b => {}
            _ => return None,
        }
    }
    Some(())
}

pub(super) fn explicit(source: &Program, work: &mut Work) -> Option<Program> {
    let mut instructions = source.instructions().to_vec();
    for ins in &mut instructions {
        work.spend(1)?;
        for a in &mut ins.assignments {
            if let Place::Memory { address, .. } = &mut a.destination {
                *address = expression(address, work)?;
            }
            a.value = expression(&a.value, work)?;
        }
        if let Control::Branch { condition, .. } | Control::Return(condition) = &mut ins.control {
            *condition = expression(condition, work)?;
        }
    }
    let view = Program::new(
        source.cfg().block(source.cfg().entry()).start,
        source.register_count(),
        instructions,
    )
    .ok()?;
    value_graph::preflight(&view, work)?;
    check(source, &view, work)?;
    Some(view)
}

#[cfg(test)]
mod tests;
