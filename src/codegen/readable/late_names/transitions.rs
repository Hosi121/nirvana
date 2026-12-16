//! Name a byte-state recurrence only when the whole allocated storage
//! group agrees. No initial image contents or symbol names are needed.
use super::*;
use crate::control_flow::analysis::ControlFlowAnalysis;

pub(in crate::codegen::readable) fn annotate(program: &Program, locals: &mut [LocalValue]) {
    let groups: BTreeMap<_, _> = locals
        .iter()
        .enumerate()
        .filter(|(_, local)| {
            local.role.is_none() && local.width == Width::U8 && local.signed_width.is_none()
        })
        .flat_map(|(i, local)| local.registers.iter().map(move |reg| (reg.0, i)))
        .collect();
    if groups.len() < 2 {
        return;
    }
    let mut writes = vec![Vec::new(); locals.len()];
    for block in program.cfg().blocks() {
        for i in &program.instructions()[block.instructions.clone()] {
            for a in &i.assignments {
                if let Place::Register(r) = a.destination
                    && let Some(&slot) = groups.get(&r.0)
                {
                    // The allocator has already proved that a copy within
                    // one slot leaves its value unchanged.
                    if !matches!(&a.value, Expr::Register(src) if groups.get(&src.0) == Some(&slot))
                    {
                        writes[slot].push((block.id, &a.value));
                    }
                }
            }
        }
    }
    let mut analysis = None;
    for (state, defs) in writes.iter().enumerate() {
        // One constant initialization and one update in a loop. Avoid
        // giving a role to a slot reused by unrelated calculations.
        let [(a, x), (b, y)] = defs.as_slice() else {
            continue;
        };
        let (init, update, value) = match (x, y) {
            (Expr::Const(_), next) => (a, b, next),
            (next, Expr::Const(_)) => (b, a, next),
            _ => continue,
        };
        let Some((row, stride, column)) = lookup(value) else {
            continue;
        };
        let Some(&token) = groups.get(&column.0) else {
            continue;
        };
        if groups.get(&row.0) != Some(&state) || token == state || locals[token].role.is_some() {
            continue;
        }
        let Some(flow) =
            analysis.get_or_insert_with(|| ControlFlowAnalysis::compute(program.cfg()).ok())
        else {
            return;
        };
        if !flow.dominates(*init, *update)
            || !flow.natural_loops().iter().any(|l| {
                l.body.contains(update)
                    && !l.body.contains(init)
                    && writes[token]
                        .iter()
                        .all(|(block, _)| l.body.contains(block))
            })
        {
            continue;
        }
        let mut keys = BTreeSet::new();
        if writes[token].iter().all(|(_, v)| match v {
            Expr::Const(k) if *k < stride => {
                keys.insert(*k);
                true
            }
            _ => false,
        }) && keys.len() >= 2
        {
            locals[state].role = Some(ValueRole::State);
            locals[token].role = Some(ValueRole::Token);
        }
    }
}

// An absolute table base plus one scaled row and one unscaled column.
// Flatten only additions. Never interpret other address operations as indices.
fn lookup(value: &Expr) -> Option<(Reg, u64, Reg)> {
    let Expr::Load {
        address,
        width: Width::U8,
    } = value
    else {
        return None;
    };
    let mut pending = vec![address.as_ref()];
    let (mut base, mut row, mut column) = (None, None, None);
    let mut additions = 0;
    while let Some(term) = pending.pop() {
        match term {
            Expr::Binary(BinaryOp::Add, a, b) if additions < 2 => {
                additions += 1;
                pending.extend([a.as_ref(), b.as_ref()]);
            }
            Expr::Const(k) if base.is_none() => base = Some(*k),
            Expr::Register(r) if column.is_none() => column = Some(*r),
            Expr::Binary(BinaryOp::Mul, a, b) if row.is_none() => {
                let (r, n) = match (&**a, &**b) {
                    (Expr::Register(r), Expr::Const(n)) | (Expr::Const(n), Expr::Register(r)) => {
                        (*r, *n)
                    }
                    _ => return None,
                };
                if !(2..=256).contains(&n) {
                    return None;
                }
                row = Some((r, n));
            }
            _ => return None,
        }
    }
    base?;
    let (r, n) = row?;
    Some((r, n, column?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::IrInstruction;

    fn roles(key: Expr, row: Reg, backedge: u64) -> [Option<ValueRole>; 2] {
        let local = |register| LocalValue {
            register,
            registers: vec![register],
            name: String::new(),
            width: Width::U8,
            address_width: None,
            signed_width: None,
            role: None,
        };
        let mut locals = [local(Reg(0)), local(Reg(1))];
        let set = |reg: Reg, value| Assignment {
            destination: reg.into(),
            value,
        };
        let site = |address, assignments, control| IrInstruction {
            address,
            size: 1,
            assignments,
            control,
        };
        let add = |x, y| Expr::binary(BinaryOp::Add, x, y);
        let scaled = Expr::binary(BinaryOp::Mul, Expr::Const(4), Expr::Register(row));
        let addr = add(Expr::Register(Reg(1)), add(scaled, Expr::Const(64)));
        let test = |target| Control::Branch {
            condition: Expr::Register(Reg(2)),
            target,
        };
        let program = Program::new(
            0,
            3,
            vec![
                site(0, vec![set(Reg(0), Expr::Const(0))], Control::Next),
                site(1, vec![set(Reg(1), Expr::Const(1))], test(3)),
                site(2, vec![set(Reg(1), key)], Control::Next),
                site(
                    3,
                    vec![set(Reg(0), Expr::load(addr, Width::U8))],
                    test(backedge),
                ),
                site(4, vec![], Control::Return(Expr::Register(Reg(0)))),
            ],
        )
        .unwrap();
        annotate(&program, &mut locals);
        locals.map(|l| l.role)
    }

    #[test]
    fn only_name_a_loop_carried_row_and_distinct_bounded_tokens() {
        assert_eq!(
            roles(Expr::Const(3), Reg(0), 1),
            [Some(ValueRole::State), Some(ValueRole::Token)]
        );
        for key in [Expr::Const(1), Expr::Const(4), Expr::Register(Reg(2))] {
            assert_eq!(roles(key, Reg(0), 1), [None, None]);
        }
        assert_eq!(roles(Expr::Const(3), Reg(2), 1), [None, None]);
        assert_eq!(roles(Expr::Const(3), Reg(0), 4), [None, None]);
    }
}
