//! Bounded purpose propagation through SSA copies, phis and word projections.
use super::*;

const MAX_DEPTH: usize = 128;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Key {
    Value(ValueId),
    Ssa(ssa::ValueId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Hint {
    Unknown,
    Constant(u64),
    Role(ValueRole),
}

pub(super) struct Resolver<'a, 'b, 'c> {
    index: &'a Index<'b>,
    cells: Option<&'a BTreeMap<StackLocation, ValueRole>>,
    memo: BTreeMap<Key, Hint>,
    active: BTreeSet<Key>,
    pub(super) work: &'c mut Work,
}

impl<'a, 'b, 'c> Resolver<'a, 'b, 'c> {
    pub(super) fn new(
        index: &'a Index<'b>,
        cells: Option<&'a BTreeMap<StackLocation, ValueRole>>,
        work: &'c mut Work,
    ) -> Self {
        Self {
            index,
            cells,
            memo: BTreeMap::new(),
            active: BTreeSet::new(),
            work,
        }
    }
    pub(super) fn resolve(&mut self, key: Key, depth: usize) -> Option<Hint> {
        self.work.spend(1)?;
        if let Some(&hint) = self.memo.get(&key) {
            return Some(hint);
        }
        if depth > MAX_DEPTH || !self.active.insert(key) {
            return Some(Hint::Unknown);
        }
        let index = self.index;
        let hint = match key {
            Key::Value(id) => {
                if let Some(&kind) = index.kinds.get(&id) {
                    Hint::Role(kind)
                } else if let Some(role) = index
                    .loads
                    .get(&id)
                    .and_then(|location| self.cells?.get(location))
                    .copied()
                {
                    Hint::Role(role)
                } else {
                    match &index.bindings.get(&id)?.operation {
                        Operation::Pure(Pure::Constant(value)) => Hint::Constant(*value),
                        Operation::ReadStorage {
                            version: Some(version),
                            ..
                        }
                        | Operation::ReadSaved {
                            version: Some(version),
                            ..
                        } => self.resolve(Key::Ssa(*version), depth + 1)?,
                        Operation::Pure(Pure::Unary(
                            op @ (UnaryOp::Extract { start: 0, .. } | UnaryOp::SignExtend(_)),
                            child,
                        )) => match self.resolve(Key::Value(*child), depth + 1)? {
                            Hint::Constant(value) => Hint::Constant(op.evaluate(value)),
                            hint => hint,
                        },
                        Operation::Pure(Pure::Binary(BinaryOp::And, left, right)) => {
                            let a = self.resolve(Key::Value(*left), depth + 1)?;
                            let b = self.resolve(Key::Value(*right), depth + 1)?;
                            match (a, b) {
                                (Hint::Constant(a), Hint::Constant(b)) => Hint::Constant(a & b),
                                (Hint::Role(role), Hint::Constant(mask))
                                | (Hint::Constant(mask), Hint::Role(role))
                                    if [
                                        Width::U8.mask(),
                                        Width::U16.mask(),
                                        Width::U32.mask(),
                                        Width::U64.mask(),
                                    ]
                                    .contains(&mask) =>
                                {
                                    Hint::Role(role)
                                }
                                _ => Hint::Unknown,
                            }
                        }
                        Operation::Select {
                            taken, not_taken, ..
                        } => {
                            let a = self.resolve(Key::Value(taken.result), depth + 1)?;
                            let b = self.resolve(Key::Value(not_taken.result), depth + 1)?;
                            join(a, b)
                        }
                        _ => Hint::Unknown,
                    }
                }
            }
            Key::Ssa(id) => match index.function.ssa().values.get(id.0)? {
                ssa::Definition::Assignment { .. } => {
                    self.resolve(Key::Value(*index.definitions.get(&id)?), depth + 1)?
                }
                ssa::Definition::Phi { inputs, .. } => {
                    let mut result = None;
                    for input in inputs {
                        let next = self.resolve(Key::Ssa(input.value), depth + 1)?;
                        result = Some(result.map_or(next, |previous| join(previous, next)));
                    }
                    result.unwrap_or(Hint::Unknown)
                }
                ssa::Definition::Initial { .. } => Hint::Unknown,
            },
        };
        self.active.remove(&key);
        self.memo.insert(key, hint);
        Some(hint)
    }
}

fn join(a: Hint, b: Hint) -> Hint {
    if a == b {
        return a;
    }
    match (a, b) {
        (Hint::Role(role), Hint::Constant(value)) | (Hint::Constant(value), Hint::Role(role))
            if value <= 64
                && matches!(
                    role,
                    ValueRole::BitCount | ValueRole::LeadingZeros | ValueRole::TrailingZeros
                ) =>
        {
            Hint::Role(role)
        }
        _ => Hint::Unknown,
    }
}
