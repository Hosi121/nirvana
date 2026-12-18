//! Make long entry regions tractable without losing transfer targets.
//! Only straight runs with no interior entry become a single sequence of
//! assignments. This is an exit-PC and RAM view. The resumable backend
//! keeps the original step and fault boundaries.
use super::*;

const MAX_RUN: usize = 8;
const MAX_ASSIGNMENTS: usize = 128;

pub(super) struct Packed {
    pub code: Vec<IrInstruction>,
    pub runs: BTreeMap<u64, Vec<u64>>,
}

// The residual arm of every computed transfer has already become Return.
// A writable table can still transfer to any PC, including inside a run:
// in that case the caller observes the actual address as an exit value.
fn reachable(entry: u64, sites: &BTreeMap<u64, &IrInstruction>) -> Option<BTreeSet<u64>> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![entry];
    while let Some(pc) = todo.pop() {
        if !seen.insert(pc) {
            continue;
        }
        let i = sites.get(&pc)?;
        match i.control {
            Control::Next => todo.push(pc.checked_add(u64::from(i.size))?),
            Control::Jump(target) => todo.push(target),
            Control::Branch { target, .. } => {
                todo.push(target);
                todo.push(pc.checked_add(u64::from(i.size))?);
            }
            Control::Return(_) => {}
        }
    }
    Some(seen)
}

pub(super) fn project(
    entry: u64,
    mut source: Vec<IrInstruction>,
    compact: bool,
) -> Result<Packed, String> {
    let sites: BTreeMap<_, _> = source.iter().map(|i| (i.address, i)).collect();
    if sites.len() != source.len() {
        return Err("overlapping region sites".into());
    }
    let live = reachable(entry, &sites).ok_or("unknown region successor")?;
    // Reachability is relative to the entry projection, where CALL and
    // unsupported effects already stop. Later code may still occur in
    // the full module. Keep any site reachable by another guarded path.
    if !compact {
        source.retain(|i| live.contains(&i.address));
        return Ok(Packed {
            code: source,
            runs: BTreeMap::new(),
        });
    }
    let mut leaders = BTreeSet::from([entry]);
    for i in &source {
        if let Control::Branch { target, .. } | Control::Jump(target) = i.control {
            leaders.insert(target);
        }
    }
    let mut code = Vec::<IrInstruction>::new();
    let mut runs = BTreeMap::<u64, Vec<u64>>::new();
    let mut count = 0;
    for pc in &live {
        let i = sites[pc];
        if !leaders.contains(pc)
            && count < MAX_RUN
            && i.control == Control::Next
            && let Some(last) = code.last_mut()
            && last.control == Control::Next
            && last.address.checked_add(u64::from(last.size)) == Some(*pc)
            && last.assignments.len() + i.assignments.len() <= MAX_ASSIGNMENTS
        {
            last.size = last.size.checked_add(i.size).ok_or("region run overflow")?;
            last.assignments.extend_from_slice(&i.assignments);
            runs.entry(last.address)
                .or_insert_with(|| vec![last.address])
                .push(*pc);
            count += 1;
        } else {
            code.push(i.clone());
            count = 1;
        }
    }
    let result = Packed { code, runs };
    if !result.valid(&sites, &live, &leaders) {
        return Err("region compaction mismatch".into());
    }
    Ok(result)
}

impl Packed {
    // Expand in source order. Check each original control, address, size,
    // and assignment, including every memory preflight and both halves of
    // a vector access. Every live PC must occur once.
    fn valid(
        &self,
        sites: &BTreeMap<u64, &IrInstruction>,
        live: &BTreeSet<u64>,
        leaders: &BTreeSet<u64>,
    ) -> bool {
        let mut expected = live.iter().copied();
        let mut runs = 0;
        for i in &self.code {
            let Some(path) = self.runs.get(&i.address) else {
                if expected.next() != Some(i.address) || sites.get(&i.address) != Some(&i) {
                    return false;
                }
                continue;
            };
            runs += 1;
            if i.control != Control::Next || path.len() < 2 || path.len() > MAX_RUN {
                return false;
            }
            let mut next = Some(i.address);
            let mut effects = i.assignments.iter();
            for &pc in path {
                if expected.next() != Some(pc)
                    || Some(pc) != next
                    || pc != i.address && leaders.contains(&pc)
                {
                    return false;
                }
                let original = sites[&pc];
                if original.control != Control::Next
                    || original
                        .assignments
                        .iter()
                        .any(|a| effects.next() != Some(a))
                {
                    return false;
                }
                next = pc.checked_add(u64::from(original.size));
            }
            if effects.next().is_some()
                || next.is_none()
                || next != i.address.checked_add(u64::from(i.size))
            {
                return false;
            }
        }
        runs == self.runs.len() && expected.next().is_none()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::{AccessKind, AccessSize, MemoryCheck, Place, Width};

    fn next(address: u64, value: Expr) -> IrInstruction {
        IrInstruction {
            address,
            size: 1,
            assignments: vec![Assignment {
                destination: Place::Register(Reg(0)),
                value,
            }],
            control: Control::Next,
        }
    }

    #[test]
    fn respect_every_interior_entry_and_the_exact_order_of_effects() {
        let mut src = vec![
            site(
                0,
                Control::Branch {
                    condition: Expr::Register(Reg(0)),
                    target: 3,
                },
            ),
            next(1, Expr::Const(10)),
            next(2, Expr::Const(11)),
            next(
                3,
                Expr::check_memory(
                    Expr::Const(16),
                    MemoryCheck::new(AccessSize::new(16).unwrap(), 16, AccessKind::Write).unwrap(),
                ),
            ),
            next(4, Expr::load(Expr::Register(Reg(0)), Width::U64)),
            site(5, Control::Return(Expr::Register(Reg(0)))),
            next(6, Expr::Const(99)), // no successor in the projected graph
        ];
        let unmerged = project(0, src.clone(), false).unwrap();
        assert_eq!(unmerged.code, src[..6]);
        assert!(unmerged.runs.is_empty());
        let mut p = project(0, src.clone(), true).unwrap();
        assert_eq!(p.runs, BTreeMap::from([(1, vec![1, 2]), (3, vec![3, 4])]));
        assert_eq!(p.code.len(), 4);
        let sites = src.iter().map(|i| (i.address, i)).collect();
        let live = reachable(0, &sites).unwrap();
        let leaders = BTreeSet::from([0, 3]);
        let valid = |p: &Packed| p.valid(&sites, &live, &leaders);
        assert!(valid(&p));
        p.code[2].assignments.swap(0, 1);
        assert!(!valid(&p));
        p.code[2].assignments.swap(0, 1);
        p.code[2].size += 1;
        assert!(!valid(&p));
        p.code[2].size -= 1;
        p.runs.get_mut(&3).unwrap().pop();
        assert!(!valid(&p));
        assert!(project(6, src.clone(), true).is_err());
        src[0].control = Control::Jump(9);
        assert!(project(0, src.clone(), false).is_err());
        assert!(project(0, src, true).is_err());
    }
}
