//! Infer constant/affine lane templates; final verification uses untouched IR.
use super::*;
use crate::model::ir::{Assignment, BinaryOp as B, Control, Expr as E, IrInstruction, Place};
use std::collections::BTreeMap;
fn template_view(source: &Program) -> Option<Program> {
    let mut rows = Vec::new();
    for block in source.cfg().blocks() {
        let body = &source.instructions()[block.instructions.clone()];
        let first = body.first()?;
        let last = body.last()?;
        let size = u32::try_from(
            last.address
                .checked_add(u64::from(last.size))?
                .checked_sub(first.address)?,
        )
        .ok()?;
        rows.push(IrInstruction {
            address: first.address,
            size,
            assignments: body
                .iter()
                .flat_map(|i| i.assignments.iter())
                .cloned()
                .collect(),
            control: last.control.clone(),
        });
    }
    Program::new(
        source.cfg().block(source.cfg().entry()).start,
        source.register_count(),
        rows,
    )
    .ok()
}
pub(super) fn build(source: &Program) -> Option<Proposal> {
    let view = template_view(source)?;
    let mut groups: BTreeMap<(usize, u64), Vec<(u64, u64)>> = BTreeMap::new();
    for i in view.instructions() {
        if !i.assignments.is_empty() {
            continue;
        }
        let Control::Branch {
            condition: E::Binary(B::Eq, a, b),
            target,
        } = &i.control
        else {
            continue;
        };
        let (E::Register(reg), E::Const(value)) = (&**a, &**b) else {
            continue;
        };
        groups
            .entry((reg.0, *target))
            .or_default()
            .push((*value, i.address));
    }
    let ((_, exit), mut rows) = groups
        .into_iter()
        .find(|(_, rows)| (MIN_LANES..=MAX_LANES).contains(&rows.len()))?;
    rows.sort();
    if rows
        .windows(2)
        .any(|w| w[0].0.checked_add(1) != Some(w[1].0))
    {
        return None;
    }
    let regions: Vec<_> = rows
        .windows(2)
        .map(|w| extraction::extract(&view, w[0].1, &[exit, w[1].1], None))
        .collect::<Result<_, _>>()
        .ok()?;
    let exit_tag = regions[0]
        .continuations()
        .iter()
        .position(|&pc| pc == exit)?;
    if regions
        .iter()
        .any(|r| r.continuations().iter().position(|&pc| pc == exit) != Some(exit_tag))
    {
        return None;
    }
    let offsets: Vec<_> = rows[..rows.len() - 1].iter().map(|r| r.0).collect();
    let counter = Reg(source.register_count() + 1);
    let template = super::parameters::programs(
        &regions.iter().map(|r| r.program()).collect::<Vec<_>>(),
        &offsets,
        counter,
    )?;
    let first = rows[0].1;
    let end = rows.last()?.0.checked_add(1)?;
    let base = source
        .instructions()
        .iter()
        .map(|i| i.address.checked_add(u64::from(i.size)))
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max()?
        .checked_add(16)?;
    let feedback = base.checked_add(2)?;
    let template_end = template
        .iter()
        .map(|i| i.address.checked_add(u64::from(i.size)))
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max()?;
    let increment = feedback.checked_add(template_end)?.checked_add(2)?;
    increment.checked_add(1)?;
    let count = source.register_count() + 2;
    let mut instructions = source.instructions().to_vec();
    instructions
        .iter_mut()
        .find(|i| i.address == first)?
        .control = Control::Jump(base);
    instructions.push(IrInstruction {
        address: base,
        size: 1,
        assignments: vec![Assignment {
            destination: counter.into(),
            value: E::Const(offsets[0]),
        }],
        control: Control::Jump(feedback),
    });
    let guard_pc = *regions[0].source_to_region().get(&first)?;
    for i in template {
        let control = match i.control {
            Control::Next => Control::Next,
            Control::Jump(pc) => Control::Jump(feedback + pc),
            Control::Branch {
                mut condition,
                target,
            } => {
                if i.address == guard_pc {
                    condition = E::binary(
                        B::Or,
                        E::binary(B::Eq, E::Register(counter), E::Const(end)),
                        condition,
                    );
                }
                Control::Branch {
                    condition,
                    target: feedback + target,
                }
            }
            Control::Return(E::Const(tag)) => match regions[0].exit(tag)? {
                extraction::Exit::ContinueAt(pc) if pc == exit => Control::Jump(exit),
                extraction::Exit::ContinueAt(pc) if pc == rows[1].1 => Control::Jump(increment),
                _ => return None,
            },
            _ => return None,
        };
        instructions.push(IrInstruction {
            address: feedback + i.address,
            size: i.size,
            assignments: i.assignments,
            control,
        });
    }
    instructions.push(IrInstruction {
        address: increment,
        size: 1,
        assignments: vec![Assignment {
            destination: Place::Register(counter),
            value: E::binary(B::Add, E::Register(counter), E::Const(1)),
        }],
        control: Control::Jump(feedback),
    });
    let candidate = Program::new(
        source.cfg().block(source.cfg().entry()).start,
        count,
        instructions,
    )
    .ok()?;
    let padded = Program::new(
        source.cfg().block(source.cfg().entry()).start,
        count,
        source.instructions().to_vec(),
    )
    .ok()?;
    let before = extraction::extract(&padded, first, &[exit], None).ok()?;
    Some(Proposal {
        source: source.clone(),
        padded,
        program: candidate,
        before,
        entries: rows.iter().map(|r| r.1).collect(),
        offsets: rows.iter().map(|r| r.0).collect(),
        exit,
        counter,
        feedback,
    })
}
