//! Local naming evidence for a byte-fed bit buffer. This describes one
//! verified path through a loop, never memory equality or a resume invariant.
use super::*;
use crate::binary::x86::{self, Addressing, Alu, Operand, Operation as Op, Shift};
use crate::codegen::goto_layout::loops::Event;
use crate::control_flow::cfg::{BlockId, Target as EdgeTarget};
use crate::model::ir::{IrInstruction, Place, Reg, Width};
use Width::{U8, U32, U64};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Field {
    base: u8,
    offset: i64,
}

fn field(address: Addressing) -> Option<Field> {
    if address.rip_relative || address.index.is_some() {
        return None;
    }
    Some(Field {
        base: address.base?,
        offset: address.displacement,
    })
}

struct Load {
    pc: u64,
    via: Option<(u8, u64)>,
}

pub(super) struct Role {
    pub name: &'static str,
    pub register: Reg,
    field: Field,
    load: Load,
    store: u64,
}

impl Role {
    pub fn evidence(&self) -> String {
        let via = self.load.via.map_or_else(String::new, |(base, pc)| {
            format!(" via r[{base}] (copy {pc:#x})")
        });
        format!(
            "/* inferred: r[{}]{}{:#x}, load {:#x}{via}, store {:#x} */",
            self.field.base,
            if self.field.offset < 0 { "-" } else { "+" },
            self.field.offset.unsigned_abs(),
            self.load.pc,
            self.store
        )
    }
}

#[derive(Default)]
pub(super) struct Roles {
    pub comparisons: BTreeMap<u64, Role>,
    pub definitions: crate::dataflow::module_values::LocalNames,
}

pub(super) fn recover(
    module: &Module,
    instructions: &BTreeMap<u64, &Instruction>,
    plan: &Plan,
    layouts: &BTreeMap<u64, LoopLayout>,
) -> Roles {
    let mut roles = Roles::default();
    for function in &plan.functions {
        let Some(layout) = layouts.get(&function.function.address) else {
            continue;
        };
        Path {
            module,
            instructions,
            function,
        }
        .collect(layout.events(), &mut roles);
    }
    roles
}

struct Path<'a> {
    module: &'a Module,
    instructions: &'a BTreeMap<u64, &'a Instruction>,
    function: &'a FunctionPlan,
}

impl Path<'_> {
    fn collect(&self, events: &[Event], roles: &mut Roles) {
        let mut scope = None;
        for (index, event) in events.iter().enumerate() {
            match *event {
                Event::Open(_) => scope = Some(index + 1),
                Event::Close(header) => {
                    if let Some(start) = scope.take()
                        && let Some(found) = self.analyze(header, &events[start..index])
                    {
                        roles.comparisons.extend(found.comparisons);
                        roles.definitions.extend(found.definitions);
                    }
                }
                Event::Block(_) => {}
            }
        }
    }

    fn block(&self, id: BlockId) -> &[IrInstruction] {
        let shape = &self.function.shape;
        &shape.instructions()[shape.cfg().block(id).instructions.clone()]
    }

    fn operation(&self, i: &IrInstruction) -> Option<Op> {
        operands::operation(self.module, self.instructions[&i.address])
    }

    // A prologue may copy the argument pointer before the initial load.
    // Check a unique path up to that load, stopping at a join, an opaque
    // effect or any clobber of either register (including XMM extracts).
    fn base_copy(&self, mut id: BlockId, before: u64, src: u8, dst: u8) -> Option<u64> {
        let cfg = self.function.shape.cfg();
        let mut work = 24usize;
        let mut block = self.block(id);
        block = &block[..block.iter().position(|i| i.address == before)?];
        loop {
            for i in block.iter().rev() {
                work = work.checked_sub(1)?;
                if let Some(Op::Mov {
                    destination: Operand::Register(to),
                    source: Operand::Register(from),
                }) = self.operation(i)
                    && (to.index, to.width, from.index, from.width) == (dst, U64, src, U64)
                {
                    return Some(i.address);
                }
                if !self.preserves(i, src, dst) {
                    return None;
                }
            }
            let [prev] = cfg.block(id).predecessors.as_slice() else {
                return None;
            };
            if id == cfg.entry() {
                return None;
            }
            id = *prev;
            block = self.block(id);
        }
    }

    fn preserves(&self, i: &IrInstruction, first: u8, second: u8) -> bool {
        matches!(
            self.instructions[&i.address],
            Instruction::Core(_) | Instruction::Vector(_)
        ) && !writes(i, first)
            && !writes(i, second)
    }

    // Search short incoming paths, never a latch. This establishes
    // evidence of one load and store pair, not a value invariant.
    fn entry_load(&self, header: BlockId, scope: &[Event], reg: u8, source: Field) -> Option<Load> {
        let cfg = self.function.shape.cfg();
        let mut work = 32usize;
        for &pre in &cfg.block(header).predecessors {
            if scope.contains(&Event::Block(pre)) {
                continue;
            }
            let mut todo = std::collections::VecDeque::from([(pre, 0)]);
            while let Some((id, depth)) = todo.pop_front() {
                work = work.checked_sub(1)?;
                let mut transparent = true;
                for i in self.block(id).iter().rev() {
                    work = work.checked_sub(1)?;
                    if let Some(Op::Mov {
                        destination: Operand::Register(dst),
                        source:
                            Operand::Memory {
                                address,
                                width: U32,
                            },
                    }) = self.operation(i)
                        && dst.index == reg
                        && dst.width == U32
                        && let Some(at) = field(address)
                        && at.offset == source.offset
                    {
                        if at.base == source.base {
                            return Some(Load {
                                pc: i.address,
                                via: None,
                            });
                        }
                        if let Some(pc) = self.base_copy(id, i.address, at.base, source.base) {
                            return Some(Load {
                                pc: i.address,
                                via: Some((at.base, pc)),
                            });
                        }
                    }
                    if !self.preserves(i, reg, source.base) {
                        transparent = false;
                        break;
                    }
                }
                if transparent && depth < 3 {
                    todo.extend(
                        cfg.block(id)
                            .predecessors
                            .iter()
                            .take(8)
                            .filter(|&&p| !scope.contains(&Event::Block(p)))
                            .map(|&p| (p, depth + 1)),
                    );
                }
            }
        }
        None
    }

    fn analyze(&self, header: BlockId, scope: &[Event]) -> Option<Roles> {
        let cfg = self.function.shape.cfg();
        let [cmp, branch] = self.block(header) else {
            return None;
        };
        let count = x86::comparison(cmp, branch, false)?;
        let Control::Branch { target, .. } = branch.control else {
            return None;
        };
        let guard = cfg.block_at(target)?;
        // A varying requirement may occupy the left operand of CMP.
        // The accumulator is the one increased by eight in the loop.
        use x86::ComparisonRhs::*;
        let (accumulator, limit) = match (count.operator, count.rhs) {
            ("<" | "<=", Immediate(0..=32) | SelfTest) => (count.register, None),
            ("<" | "<=", Register(reg)) => (count.register, Some(reg)),
            (">" | ">=", Register(reg)) => (reg, Some(count.register)),
            _ => return None,
        };
        if count.width != U32
            || !scope.contains(&Event::Block(guard))
            || scope.contains(&Event::Block(cfg.block_at(cfg.block(header).end)?))
        {
            return None;
        }
        let [setup @ .., load, test, jump] = self.block(guard) else {
            return None;
        };
        let Op::Mov {
            destination: Operand::Register(dst),
            source:
                Operand::Memory {
                    address,
                    width: U32,
                },
        } = self.operation(load)?
        else {
            return None;
        };
        let available = field(address)?;
        let bits = accumulator.0 as u8;
        // The guard can fetch a new stream pointer on every iteration.
        // Bind exactly that load, never reuse a previous pointer value.
        let stream = match setup {
            [] => None,
            [i] => {
                let Op::Mov {
                    destination: Operand::Register(p),
                    source:
                        Operand::Memory {
                            address,
                            width: U64,
                        },
                } = self.operation(i)?
                else {
                    return None;
                };
                if p.width != U64 || p.index != available.base || p.index == bits {
                    return None;
                }
                Some((i.address, field(address)?))
            }
            _ => return None,
        };
        let check = x86::comparison(test, jump, false)?;
        let Control::Branch { target: empty, .. } = jump.control else {
            return None;
        };
        let update = cfg.block_at(cfg.block(guard).end)?;
        if check.operator != "=="
            || !matches!(
                check.rhs,
                x86::ComparisonRhs::Immediate(0) | x86::ComparisonRhs::SelfTest
            )
            || check.width != U32
            || dst.index as usize != check.register.0
            || dst.width != U32
            || check.register == accumulator
            || scope.contains(&Event::Block(cfg.block_at(empty)?))
            || !scope.contains(&Event::Block(update))
            || !cfg
                .block(update)
                .successors
                .iter()
                .any(|e| e.target == EdgeTarget::Block(header))
        {
            return None;
        }
        let mut scan = Scan::default();
        scan.values[bits as usize] = Some(Value::Count);
        scan.values[dst.index as usize] = Some(Value::Word(available));
        let body = self.block(update);
        if body.len() > 32 {
            return None;
        }
        for i in body {
            scan.observe(self.operation(i)?, i.address)?;
        }
        let (counter, store) = scan.counter?;
        let (buffer, cursor) = scan.packed?;
        if scan.values[bits as usize] != Some(Value::More)
            || stream.is_some_and(|(_, field)| {
                field.base != counter.base || field.base == available.base
            })
            || limit.is_some_and(|r| {
                self.block(guard)
                    .iter()
                    .chain(body)
                    .any(|i| writes(i, r.0 as u8))
            })
            || cursor.base != available.base
            || counter.base != buffer.base
            || scan.next != Some(cursor)
            || scan.less?.0 != available
            || [counter.base, available.base]
                .iter()
                .any(|&base| writes(load, base) || body.iter().any(|i| writes(i, base)))
        {
            return None;
        }
        let origin = self.entry_load(header, scope, bits, counter)?;
        // Publish names only for definitions tied to the verified fields.
        // Other loads in the same block may have an unrelated purpose.
        let mut definitions = BTreeMap::new();
        if let Some((pc, _)) = stream {
            definitions.insert((pc, available.base as usize), "input_stream");
        }
        for (pc, register, value) in scan.definitions {
            let name = match value {
                Value::Pointer(f) if f == cursor => "input_cursor",
                Value::Next(f) if f == cursor => "next_cursor",
                Value::Word(f) if f == buffer => "bit_buffer",
                Value::Shifted(f) if f == buffer => "shifted_buffer",
                Value::Byte(f) if f == cursor => "input_byte",
                Value::Packed(b, p) if (b, p) == (buffer, cursor) => "refilled_buffer",
                Value::More if register == accumulator => "new_bit_count",
                Value::Less(f) if f == available => "remaining_bytes",
                _ => continue,
            };
            definitions.insert((pc, register.0), name);
        }
        let comparisons = BTreeMap::from([
            (
                cmp.address,
                Role {
                    name: "buffered_bits",
                    register: accumulator,
                    field: counter,
                    load: origin,
                    store,
                },
            ),
            (
                test.address,
                Role {
                    name: "input_remaining",
                    register: check.register,
                    field: available,
                    load: Load {
                        pc: load.address,
                        via: None,
                    },
                    store: scan.less?.1,
                },
            ),
        ]);
        Some(Roles {
            comparisons,
            definitions,
        })
    }
}

fn writes(i: &IrInstruction, reg: u8) -> bool {
    i.assignments
        .iter()
        .any(|a| a.destination == Place::Register(Reg(reg as usize)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Count,
    More,
    Word(Field),
    Less(Field),
    Pointer(Field),
    Next(Field),
    Byte(Field),
    Shifted(Field),
    Packed(Field, Field),
}

#[derive(Default)]
struct Scan {
    values: [Option<Value>; 16],
    definitions: Vec<(u64, Reg, Value)>,
    stores: Vec<(Field, Width)>,
    counter: Option<(Field, u64)>,
    less: Option<(Field, u64)>,
    packed: Option<(Field, Field)>,
    next: Option<Field>,
}

impl Scan {
    fn observe(&mut self, op: Op, pc: u64) -> Option<()> {
        use Operand::{Immediate, Memory, Register};
        use Value::*;
        // Distinct fields can share a base, but overlapping stores make
        // their apparent roles ambiguous. Never assume disjoint pointers.
        if let Op::Mov {
            destination: Memory { address, width },
            ..
        }
        | Op::Alu {
            destination: Memory { address, width },
            ..
        } = op
        {
            let dst = field(address)?;
            for &(old, size) in &self.stores {
                if dst.base == old.base
                    && old.offset < dst.offset + width.bytes() as i64
                    && dst.offset < old.offset + size.bytes() as i64
                {
                    return None;
                }
            }
            self.stores.push((dst, width));
        }
        let (dst, value) = match op {
            Op::Mov {
                destination: Register(dst),
                source: Memory { address, width },
            } => {
                let f = field(address)?;
                (
                    dst,
                    match width {
                        U32 => Word(f),
                        U64 => Pointer(f),
                        _ => return None,
                    },
                )
            }
            Op::Extend {
                destination: dst,
                source: Memory { address, width: U8 },
                signed: false,
            } => {
                let at = field(address)?;
                let Pointer(cursor) = self.values[at.base as usize]? else {
                    return None;
                };
                if at.offset != 0 {
                    return None;
                }
                (dst, Byte(cursor))
            }
            Op::Alu {
                kind,
                destination: Register(dst),
                source,
            } => {
                let old = self.values[dst.index as usize]?;
                let value = match (kind, old, source) {
                    (Alu::Add, Count, Immediate(8)) => More,
                    (Alu::Sub, Word(f), Immediate(1)) => Less(f),
                    (Alu::Add, Pointer(f), Immediate(1)) => Next(f),
                    (Alu::Or, left, Register(right)) => {
                        match (left, self.values[right.index as usize]?) {
                            (Shifted(buf), Byte(ptr)) | (Byte(ptr), Shifted(buf)) => {
                                Packed(buf, ptr)
                            }
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                (dst, value)
            }
            Op::Shift {
                kind: Shift::Left,
                destination: Register(dst),
                count: Immediate(8),
            } => {
                let Word(buf) = self.values[dst.index as usize]? else {
                    return None;
                };
                (dst, Shifted(buf))
            }
            Op::Mov {
                destination: Memory { address, width },
                source: Register(src),
            } => {
                let f = field(address)?;
                match (self.values[src.index as usize]?, width) {
                    (More, U32) if self.counter.is_none() => self.counter = Some((f, pc)),
                    (Less(old), U32) if old == f && self.less.is_none() => {
                        self.less = Some((f, pc))
                    }
                    (Next(old), U64) if old == f && self.next.is_none() => self.next = Some(f),
                    (Packed(buf, ptr), U32) if buf == f && self.packed.is_none() => {
                        self.packed = Some((buf, ptr))
                    }
                    _ => return None,
                }
                return Some(());
            }
            // A separate field may be incremented on this path.
            Op::Alu {
                kind: Alu::Add,
                destination: Memory { width: U32, .. },
                source: Immediate(1),
            }
            | Op::Branch { .. }
            | Op::Jump(_)
            | Op::Nop => return Some(()),
            _ => return None,
        };
        let width = if matches!(value, Pointer(_) | Next(_)) {
            U64
        } else {
            U32
        };
        if dst.width != width {
            return None;
        }
        self.values[dst.index as usize] = Some(value);
        self.definitions.push((pc, Reg(dst.index as usize), value));
        Some(())
    }
}
