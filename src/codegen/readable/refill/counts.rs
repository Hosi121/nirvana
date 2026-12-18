//! Prove the identity of a count across consecutive refill loops. Use only
//! loads of the observed count field, copies and updates stored back there.
//! An unknown predecessor taints every dependent, even across a cycle.
use super::*;

pub(super) fn recover(
    defs: &Defs<'_>,
    program: &Program,
    params: &[Reg],
    count: Field,
) -> BTreeSet<usize> {
    let mut stored = BTreeSet::new();
    for a in program.instructions().iter().flat_map(|i| &i.assignments) {
        if let Place::Memory {
            address,
            width: U32,
        } = &a.destination
            && defs.field(address) == Some(count)
            && let Some(r) = reg(word(&a.value)).and_then(|r| defs.root(r))
        {
            stored.insert(r.0);
        }
    }

    let mut origins = origins::Origins::default();
    origins.unknown.extend(params.iter().map(|r| r.0));
    for (&id, values) in &defs.values {
        for value in values {
            let v = word(value);
            if matches!(v, Expr::Load { .. }) && defs.load(v, U32) == Some(count) {
                origins.seeds.insert(id, count.base.0);
                continue;
            }
            let input = match v {
                Expr::Register(r) => Some(*r),
                Expr::Binary(op, x, y)
                    if values.len() == 1
                        && stored.contains(&id)
                        && ((*op == Add && **y == Expr::Const(8))
                            || (*op == Sub
                                && matches!(**y, Expr::Const(1..=32) | Expr::Register(_)))) =>
                {
                    reg(word(x))
                }
                _ => None,
            };
            if let Some(input) = input {
                origins.link(input.0, id);
            } else {
                origins.unknown.insert(id);
            }
        }
    }
    origins.solve().into_keys().collect()
}
