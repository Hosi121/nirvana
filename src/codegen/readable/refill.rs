//! Infer input roles after web splitting, masking and load propagation.
//! This is naming evidence for one update block. It is never evidence
//! that separate loads agree or that the two input bases cannot alias.
use super::*;
use crate::model::ir::UnaryOp;
use BinaryOp::{Add, Or, Shl, Sub};
use Width::{U8, U32, U64};

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(super) struct Names(BTreeMap<usize, &'static str>);

impl Names {
    pub fn get(&self, reg: Reg) -> Option<&'static str> {
        self.0.get(&reg.0).copied()
    }

    pub fn common(&self, regs: &[Reg]) -> Option<&'static str> {
        let first = self.get(*regs.first()?)?;
        regs.iter()
            .all(|&r| self.get(r) == Some(first))
            .then_some(first)
    }

    // The existing source-local allocator proposes a partition and checks
    // read correspondence for the complete map, including unknown values.
    pub fn lineages(&self, eligible: &[Reg]) -> Vec<(Reg, usize)> {
        let mut ids = BTreeMap::new();
        eligible
            .iter()
            .filter_map(|&reg| {
                let label = self.get(reg)?;
                let next = ids.len();
                Some((reg, *ids.entry(label).or_insert(next)))
            })
            .collect()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Field {
    base: Reg,
    offset: u64,
}

struct Defs<'a>(BTreeMap<usize, Vec<&'a Expr>>);

impl<'a> Defs<'a> {
    fn single(&self, reg: Reg) -> Option<&'a Expr> {
        let [expr] = self.0.get(&reg.0)?.as_slice() else {
            return None;
        };
        Some(expr)
    }

    // Follow only unambiguous copies. The bound also cuts self-cycles.
    fn root(&self, mut reg: Reg) -> Option<Reg> {
        for _ in 0..8 {
            let Some(Expr::Register(next)) = self.single(reg) else {
                return Some(reg);
            };
            reg = *next;
        }
        None
    }

    fn source<'b>(&'b self, expr: &'b Expr) -> &'b Expr {
        if let Expr::Register(reg) = expr
            && let Some(value) = self.root(*reg).and_then(|r| self.single(r))
        {
            value
        } else {
            expr
        }
    }

    fn field(&self, addr: &Expr) -> Option<Field> {
        let (base, offset) = match self.source(addr) {
            Expr::Binary(Add, a, b) => match (&**a, &**b) {
                (Expr::Register(r), Expr::Const(n)) | (Expr::Const(n), Expr::Register(r)) => {
                    (*r, *n)
                }
                _ => return None,
            },
            _ => (reg(addr)?, 0),
        };
        Some(Field {
            base: self.root(base)?,
            offset,
        })
    }

    fn load(&self, value: &Expr, width: Width) -> Option<Field> {
        let Expr::Load { address, width: w } = self.source(value) else {
            return None;
        };
        (*w == width).then(|| self.field(address))?
    }
}

fn reg(value: &Expr) -> Option<Reg> {
    if let Expr::Register(r) = value {
        Some(*r)
    } else {
        None
    }
}

fn word(value: &Expr) -> &Expr {
    match value {
        Expr::Unary(
            UnaryOp::Extract {
                start: 0,
                width: U32,
            },
            inner,
        ) => inner,
        _ => value,
    }
}

fn operation(value: &Expr, kind: BinaryOp, n: u64) -> Option<&Expr> {
    let Expr::Binary(op, x, y) = value else {
        return None;
    };
    (*op == kind && **y == Expr::Const(n)).then_some(x)
}

#[derive(Clone, Copy)]
struct Store<'a> {
    field: Field,
    width: Width,
    value: &'a Expr,
}

struct Refill {
    count: Field,
    buffer: Field,
    available: Field,
    cursor: Field,
    count_reg: Reg,
    cursor_reg: Reg,
}

impl Refill {
    fn recognize(defs: &Defs<'_>, stores: &[Store<'_>], packed: &Store<'_>) -> Option<Self> {
        if packed.width != U32 {
            return None;
        }
        let Expr::Binary(Or, a, b) = word(defs.source(packed.value)) else {
            return None;
        };
        let (byte, buffer) =
            [(&**a, &**b), (&**b, &**a)]
                .into_iter()
                .find_map(|(byte, shifted)| {
                    let x = operation(word(defs.source(shifted)), Shl, 8)?;
                    Some((byte, defs.load(x, U32)?))
                })?;
        if buffer != packed.field {
            return None;
        }
        let Expr::Load { address, width: U8 } = defs.source(byte) else {
            return None;
        };
        let cursor_reg = defs.root(reg(address)?)?;
        let cursor = defs.load(address, U64)?;
        if cursor.base == buffer.base {
            return None;
        }
        let mut next = false;
        let mut count = None;
        let mut available = None;
        for s in stores {
            let v = defs.source(s.value);
            if s.field == cursor && s.width == U64 {
                next = defs.root(reg(operation(v, Add, 1)?)?)? == cursor_reg;
            } else if s.width == U32 && s.field.base == buffer.base && s.field != buffer {
                let r = reg(operation(word(v), Add, 8)?)?;
                if count.replace((s.field, r)).is_some() {
                    return None;
                }
            } else if s.width == U32
                && s.field.base == cursor.base
                && let Some(old) = operation(word(v), Sub, 1)
            {
                if available.is_some() || defs.load(old, U32)? != s.field {
                    return None;
                }
                available = Some(s.field);
            }
        }
        let (count, count_reg) = count?;
        let available = available?;
        if !next || available == cursor {
            return None;
        }
        Some(Self {
            count,
            buffer,
            available,
            cursor,
            count_reg,
            cursor_reg,
        })
    }
}

impl Field {
    fn overlaps(self, width: Width, other: Self, other_width: Width) -> bool {
        self.base == other.base
            && (other.offset.wrapping_sub(self.offset) < u64::from(width.bits() / 8)
                || self.offset.wrapping_sub(other.offset) < u64::from(other_width.bits() / 8))
    }
}

fn stores<'a>(
    defs: &Defs<'_>,
    instructions: &'a [crate::model::ir::IrInstruction],
) -> Option<Vec<Store<'a>>> {
    let mut result = Vec::new();
    for a in instructions.iter().flat_map(|i| &i.assignments) {
        if let Place::Memory { address, width } = &a.destination {
            let field = defs.field(address)?;
            if result.len() == 5
                || result
                    .iter()
                    .any(|s: &Store| s.field.overlaps(s.width, field, *width))
            {
                return None;
            }
            result.push(Store {
                field,
                width: *width,
                value: &a.value,
            });
        }
    }
    Some(result)
}

struct Counter {
    low: Field,
    high: Field,
    sum: Reg,
}

impl Counter {
    fn recognize(
        defs: &Defs<'_>,
        program: &Program,
        control: &Control,
        block: &[Store<'_>],
        stream: Reg,
    ) -> Option<Self> {
        let Control::Branch { condition, target } = control else {
            return None;
        };
        let sum = defs.root(reg(operation(condition, BinaryOp::Eq, 0)?)?)?;
        let increment = |s: &Store| {
            let old = operation(word(defs.source(s.value)), Add, 1)?;
            (s.width == U32 && defs.load(old, U32)? == s.field).then_some(s.field)
        };
        let low = block
            .iter()
            .find_map(|s| (defs.root(reg(s.value)?)? == sum).then_some(increment(s)?))?;
        if low.base != stream {
            return None;
        }
        let cfg = program.cfg();
        let successor = cfg.block(cfg.block_at(*target)?);
        if successor.instructions.len() > 48 {
            return None;
        }
        let carry = stores(
            defs,
            &program.instructions()[successor.instructions.clone()],
        )?;
        let [store] = carry.as_slice() else {
            return None;
        };
        let high = increment(store)?;
        (high.base == stream
            && high.offset == low.offset.checked_add(4)?
            && !block.iter().any(|s| s.field.overlaps(s.width, high, U32)))
        .then_some(Self { low, high, sum })
    }
}

impl Refill {
    fn names(
        &self,
        defs: &Defs<'_>,
        program: &Program,
        params: &[Reg],
        counter: Option<Counter>,
    ) -> Option<Names> {
        let input = |r| params.contains(&r) && !defs.0.contains_key(&r.0);
        let state = self.buffer.base;
        let stream = self.cursor.base;
        if !input(state) {
            return None;
        }
        if !input(stream) {
            let pointer = defs.load(defs.single(stream)?, U64)?;
            if pointer.base != state
                || pointer.overlaps(U64, self.count, U32)
                || pointer.overlaps(U64, self.buffer, U32)
            {
                return None;
            }
        }

        // Follow updates only when the result really goes back to the same
        // field. A shift index derived from the count can have another role.
        let mut bits = BTreeSet::new();
        for a in program.instructions().iter().flat_map(|i| &i.assignments) {
            if let Place::Memory {
                address,
                width: U32,
            } = &a.destination
                && defs.field(address) == Some(self.count)
                && let Some(r) = reg(&a.value)
                && let Some(v) = defs.single(defs.root(r)?)
                && let Expr::Binary(op, x, y) = word(v)
                && **x == Expr::Register(self.count_reg)
                && ((*op == Add && **y == Expr::Const(8))
                    || (*op == Sub && matches!(**y, Expr::Const(1..=32) | Expr::Register(_))))
            {
                bits.insert(defs.root(r)?.0);
            }
        }
        let mut initialized = false;
        for src in defs.0.get(&self.count_reg.0)? {
            if defs.load(src, U32) == Some(self.count) {
                initialized = true;
            } else if !bits.contains(&defs.root(reg(src)?)?.0) {
                return None;
            }
        }
        if !initialized || params.contains(&self.count_reg) {
            return None;
        }

        let mut names = Names::default();
        names.0.insert(state.0, "bit_state");
        names.0.insert(stream.0, "input_stream");
        for &index in defs.0.keys() {
            let r = Reg(index);
            let Some(root) = defs.root(r) else { continue };
            let name = if root == stream && !input(stream) {
                "input_stream"
            } else if root == self.count_reg || bits.contains(&root.0) {
                "buffered_bits"
            } else if root == self.cursor_reg {
                "input_cursor"
            } else if counter.as_ref().is_some_and(|c| c.sum == root) {
                "consumed_low"
            } else if let Some(v) = defs.single(root) {
                if let Some(field) = defs.load(v, U32) {
                    if field == self.buffer {
                        "bit_buffer"
                    } else if field == self.available {
                        "input_remaining"
                    } else if field == self.count {
                        "buffered_bits"
                    } else if counter.as_ref().is_some_and(|c| c.high == field) {
                        "consumed_high"
                    } else {
                        continue;
                    }
                } else if defs.load(v, U8)
                    == Some(Field {
                        base: self.cursor_reg,
                        offset: 0,
                    })
                {
                    "input_byte"
                } else if let Some(c) = &counter
                    && let Expr::Binary(Add, _, _) = v
                {
                    if defs.field(v) == Some(c.low) {
                        "consumed_low_addr"
                    } else if defs.field(v) == Some(c.high) {
                        "consumed_high_addr"
                    } else {
                        continue;
                    }
                } else {
                    continue;
                }
            } else {
                continue;
            };
            if params.contains(&r) {
                return None;
            }
            names.0.insert(r.0, name);
        }
        Some(names)
    }
}

pub(super) fn recover(program: &Program, params: &[Reg]) -> Option<Names> {
    if program.register_count() > 4096 {
        return None;
    }
    let mut defs = Defs(BTreeMap::new());
    for (index, a) in program
        .instructions()
        .iter()
        .flat_map(|i| &i.assignments)
        .enumerate()
    {
        if index >= 65_536 {
            return None;
        }
        if let Place::Register(r) = a.destination {
            defs.0.entry(r.0).or_default().push(&a.value);
        }
    }
    let mut found = None;
    for block in program.cfg().blocks() {
        if block.instructions.len() > 48 {
            continue;
        }
        let instructions = &program.instructions()[block.instructions.clone()];
        let Some(stores) = stores(&defs, instructions) else {
            continue;
        };
        if stores.len() < 4 {
            continue;
        }
        for packed in &stores {
            let Some(refill) = Refill::recognize(&defs, &stores, packed) else {
                continue;
            };
            if found.is_some() {
                return None;
            }
            let counter = Counter::recognize(
                &defs,
                program,
                &instructions.last()?.control,
                &stores,
                refill.cursor.base,
            );
            found = Some((refill, counter));
        }
    }
    let (refill, counter) = found?;
    refill.names(&defs, program, params, counter)
}
