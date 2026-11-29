use crate::model::ir::{
    Assignment, BinaryOp as B, Control, Expr as E, IrInstruction, Place, Program, Reg,
};
fn expression(
    values: &[&E],
    offsets: &[u64],
    counter: Reg,
    work: &mut usize,
    depth: usize,
) -> Option<E> {
    if *work == 0 || depth > 64 {
        return None;
    }
    *work -= 1;
    let first = *values.first()?;
    if values.iter().all(|e| *e == first) {
        return Some(first.clone());
    }
    match first {
        E::Const(_) => {
            let actual: Vec<_> = values
                .iter()
                .map(|e| if let E::Const(v) = e { Some(*v) } else { None })
                .collect::<Option<_>>()?;
            if offsets.iter().all(|&k| k < 64)
                && actual.iter().zip(offsets).all(|(&v, &k)| v == 1u64 << k)
            {
                return Some(E::binary(B::Shl, E::Const(1), E::Register(counter)));
            }
            let stride = offsets[1].checked_sub(offsets[0])?;
            if stride != 1 {
                return None;
            }
            let a = actual[1].wrapping_sub(actual[0]);
            let b = actual[0].wrapping_sub(a.wrapping_mul(offsets[0]));
            if !actual
                .iter()
                .zip(offsets)
                .all(|(&v, &k)| v == a.wrapping_mul(k).wrapping_add(b))
            {
                return None;
            }
            let mut result = E::Register(counter);
            if a != 1 {
                result = E::binary(B::Mul, E::Const(a), result);
            }
            if b != 0 {
                result = E::binary(B::Add, result, E::Const(b));
            }
            Some(result)
        }
        E::Unary(op, _) => {
            let children = values
                .iter()
                .map(|e| match e {
                    E::Unary(o, v) if o == op => Some(&**v),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            Some(E::unary(
                *op,
                expression(&children, offsets, counter, work, depth + 1)?,
            ))
        }
        E::Binary(op, _, _) => {
            let (mut a, mut b) = (Vec::new(), Vec::new());
            for e in values {
                let E::Binary(o, l, r) = e else {
                    return None;
                };
                if o != op {
                    return None;
                }
                a.push(&**l);
                b.push(&**r);
            }
            Some(E::binary(
                *op,
                expression(&a, offsets, counter, work, depth + 1)?,
                expression(&b, offsets, counter, work, depth + 1)?,
            ))
        }
        E::Load { width, .. } => {
            let children = values
                .iter()
                .map(|e| match e {
                    E::Load { address, width: w } if w == width => Some(&**address),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            Some(E::load(
                expression(&children, offsets, counter, work, depth + 1)?,
                *width,
            ))
        }
        E::Select { .. } => {
            let (mut c, mut a, mut b) = (Vec::new(), Vec::new(), Vec::new());
            for e in values {
                let E::Select {
                    condition,
                    taken,
                    not_taken,
                } = e
                else {
                    return None;
                };
                c.push(&**condition);
                a.push(&**taken);
                b.push(&**not_taken);
            }
            Some(E::select(
                expression(&c, offsets, counter, work, depth + 1)?,
                expression(&a, offsets, counter, work, depth + 1)?,
                expression(&b, offsets, counter, work, depth + 1)?,
            ))
        }
        _ => None,
    }
}
pub(super) fn programs(
    programs: &[&Program],
    offsets: &[u64],
    counter: Reg,
) -> Option<Vec<IrInstruction>> {
    if programs.len() != offsets.len() || programs.len() < 3 {
        return None;
    }
    let first = programs[0];
    if programs
        .iter()
        .any(|p| p.instructions().len() != first.instructions().len())
    {
        return None;
    }
    let mut work = 65536;
    let mut result = Vec::new();
    for (index, base) in first.instructions().iter().enumerate() {
        let rows: Vec<_> = programs.iter().map(|p| &p.instructions()[index]).collect();
        if rows.iter().any(|i| {
            i.address != base.address
                || i.size != base.size
                || i.assignments.len() != base.assignments.len()
        }) {
            return None;
        }
        let mut assignments = Vec::new();
        for (n, a) in base.assignments.iter().enumerate() {
            let destination = match &a.destination {
                Place::Register(reg) => {
                    if rows
                        .iter()
                        .any(|i| i.assignments[n].destination != a.destination)
                    {
                        return None;
                    }
                    Place::Register(*reg)
                }
                Place::Memory { width, .. } => {
                    let children = rows
                        .iter()
                        .map(|i| match &i.assignments[n].destination {
                            Place::Memory { address, width: w } if w == width => Some(address),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()?;
                    Place::Memory {
                        address: expression(&children, offsets, counter, &mut work, 0)?,
                        width: *width,
                    }
                }
            };
            let values: Vec<_> = rows.iter().map(|i| &i.assignments[n].value).collect();
            assignments.push(Assignment {
                destination,
                value: expression(&values, offsets, counter, &mut work, 0)?,
            });
        }
        let control = match &base.control {
            Control::Branch { target, .. } => {
                let children = rows
                    .iter()
                    .map(|i| match &i.control {
                        Control::Branch {
                            condition,
                            target: t,
                        } if t == target => Some(condition),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                Control::Branch {
                    condition: expression(&children, offsets, counter, &mut work, 0)?,
                    target: *target,
                }
            }
            Control::Return(_) => {
                let children = rows
                    .iter()
                    .map(|i| match &i.control {
                        Control::Return(v) => Some(v),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                Control::Return(expression(&children, offsets, counter, &mut work, 0)?)
            }
            other => {
                if rows.iter().any(|i| &i.control != other) {
                    return None;
                }
                other.clone()
            }
        };
        result.push(IrInstruction {
            address: base.address,
            size: base.size,
            assignments,
            control,
        });
    }
    Some(result)
}
