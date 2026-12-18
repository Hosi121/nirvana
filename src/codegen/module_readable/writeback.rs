//! Identify shared, contiguous writeback blocks on a path to RET. Names
//! describe the ordinary path; no instruction or memory access is moved.
use super::*;
use crate::binary::x86::{self, Alu, Operand, Operation};
use crate::control_flow::cfg::BasicBlock;
use crate::model::ir::{BinaryOp, IrInstruction, Place, Reg, Width};

#[derive(Default)]
pub(super) struct Notes {
    suffixes: BTreeMap<u64, String>,
    comments: BTreeMap<u64, String>,
}

impl Notes {
    pub fn suffix(&self, pc: u64) -> &str {
        self.suffixes.get(&pc).map_or("", String::as_str)
    }

    pub fn comment(&self, pc: u64) -> &str {
        self.comments.get(&pc).map_or("", String::as_str)
    }
}

struct Path<'a> {
    module: &'a Module,
    instructions: &'a BTreeMap<u64, &'a Instruction>,
    function: &'a FunctionPlan,
}

pub(super) fn recover(
    module: &Module,
    instructions: &BTreeMap<u64, &Instruction>,
    plan: &Plan,
) -> Notes {
    let mut notes = Notes::default();
    for function in plan.functions.iter().filter(|f| f.structured.is_none()) {
        let path = Path {
            module,
            instructions,
            function,
        };
        for block in function.shape.cfg().blocks() {
            if block.predecessors.len() >= 2 && block.instructions.len() <= 96 {
                path.record(block, &mut notes);
            }
        }
    }
    notes
}

struct ResultSite {
    pc: u64,
    value: u32,
    taken_at: Option<u64>,
}

fn writes_result(i: &IrInstruction) -> bool {
    i.assignments
        .iter()
        .any(|a| a.destination == Place::Register(Reg(x86::RAX)))
}

struct Store {
    pc: u64,
    base: Reg,
    offset: u64,
    size: u64,
}

impl Store {
    fn new(pc: u64, address: &Expr, size: u64) -> Option<Self> {
        let Expr::Binary(BinaryOp::Add, left, right) = address else {
            return None;
        };
        let (Expr::Const(offset), Expr::Register(base)) = (&**left, &**right) else {
            return None;
        };
        if *offset > i32::MAX as u64 || base.0 >= 16 || base.0 == x86::RSP {
            return None;
        }
        Some(Self {
            pc,
            base: *base,
            offset: *offset,
            size,
        })
    }
}

impl Path<'_> {
    fn body(&self, block: &BasicBlock) -> &[IrInstruction] {
        &self.function.shape.instructions()[block.instructions.clone()]
    }

    fn bytes(&self, i: &IrInstruction) -> Option<&[u8]> {
        let image = &self.module.image;
        let offset = image.memory_offset(i.address, i.size as usize)?;
        image.memory.get(offset..)
    }

    fn stores(&self, block: &BasicBlock) -> Option<Vec<Store>> {
        let mut stores = Vec::new();
        let mut written = [false; 16];
        for i in self.body(block) {
            match self.instructions[&i.address] {
                Instruction::Core(_) => {
                    for a in &i.assignments {
                        if let Place::Memory { address, width } = &a.destination {
                            stores.push(Store::new(i.address, address, width.bytes() as u64)?);
                        }
                    }
                }
                Instruction::Vector(v) => {
                    // A full vector preflight covers multiple scalar IR stores.
                    // Only count the original access after matching every effect.
                    if x86::decode_vector_at(self.bytes(i)?, i.address).ok()? != *v {
                        return None;
                    }
                    if let Some(m) = &v.memory
                        && m.access == AccessKind::Write
                    {
                        stores.push(Store::new(i.address, &m.address, u64::from(m.width))?);
                    }
                }
                Instruction::Return { .. } => {}
                _ => return None,
            }
            for a in &i.assignments {
                if let Place::Register(r) = a.destination
                    && r.0 < 16
                {
                    written[r.0] = true;
                }
            }
        }
        if stores.len() < 2 {
            return None;
        }
        stores.sort_by_key(|s| s.offset);
        let base = stores[0].base;
        if written[base.0]
            || stores.iter().any(|s| s.base != base)
            || stores
                .windows(2)
                .any(|w| w[0].offset + w[0].size != w[1].offset)
        {
            return None;
        }
        Some(stores)
    }

    // Follow the lexical exit path only. An alternate branch (e.g. stack
    // check failure) need not reach RET and is deliberately left explicit.
    fn return_pc(&self, first: &BasicBlock) -> Option<u64> {
        let cfg = self.function.shape.cfg();
        let mut block = first;
        for _ in 0..=2 {
            if block.instructions.len() > 96 {
                return None;
            }
            for i in self.body(block) {
                match self.instructions[&i.address] {
                    Instruction::Return { .. } => return Some(i.address),
                    Instruction::Core(_) | Instruction::Vector(_) => {}
                    _ => return None,
                }
                if writes_result(i) {
                    return None;
                }
            }
            if !matches!(
                self.body(block).last()?.control,
                Control::Next | Control::Branch { .. }
            ) {
                return None;
            }
            block = cfg.block(cfg.block_at(block.end)?);
        }
        None
    }

    fn result(&self, block: &BasicBlock, join: u64) -> Option<ResultSite> {
        let body = self.body(block);
        let last = body.last()?;
        let taken_at = match last.control {
            Control::Jump(target) if target == join => None,
            Control::Next if block.end == join => None,
            Control::Branch { target, .. } if target == join => Some(last.address),
            _ => return None,
        };
        // Find the last actual definition on this edge. Opaque effects,
        // including calls, must stop the search even with an empty shape.
        let producer = body.iter().rev().take(32).find(|i| {
            !matches!(
                self.instructions[&i.address],
                Instruction::Core(_) | Instruction::Vector(_)
            ) || writes_result(i)
        })?;
        let decoded = x86::decode_at(self.bytes(producer)?, producer.address).ok()?;
        let Instruction::Core(core) = self.instructions[&producer.address] else {
            return None;
        };
        if x86::lift_instruction(decoded).ok()? != *core {
            return None;
        }
        let eax = Operand::Register(x86::Register {
            index: x86::RAX as u8,
            width: Width::U32,
            shift: 0,
        });
        let value = match decoded.operation {
            Operation::Mov {
                destination,
                source: Operand::Immediate(n),
            } if destination == eax => n as u32,
            Operation::Alu {
                kind: Alu::Xor,
                destination,
                source,
            } if destination == eax && source == eax => 0,
            _ => return None,
        };
        Some(ResultSite {
            pc: producer.address,
            value,
            taken_at,
        })
    }

    fn record(&self, block: &BasicBlock, notes: &mut Notes) -> Option<()> {
        let stores = self.stores(block)?;
        let ret = self.return_pc(block)?;
        let results: Vec<_> = block
            .predecessors
            .iter()
            .filter_map(|&p| self.result(self.function.shape.cfg().block(p), block.start))
            .collect();
        let first = results.first()?.value;
        if !results.iter().any(|r| r.value != first) {
            return None;
        }
        let base = stores[0].base.0;
        let start = stores[0].offset;
        let last = stores.last()?;
        let end = last.offset + last.size;
        notes.suffixes.insert(block.start, "_writeback".into());
        notes.comments.insert(block.start, format!(
            " /* writeback r[{base}]+{start:#x}..{:#x} ({} bytes, {} stores), r[0] to RET {ret:#x} on fallthrough */",
            end - 1, end-start, stores.len()));
        for store in stores {
            write!(
                notes.comments.entry(store.pc).or_default(),
                " /* field r[{base}]+{:#x} ({} bytes) */",
                store.offset,
                store.size
            )
            .unwrap();
        }
        for ResultSite {
            pc,
            value,
            taken_at,
        } in results
        {
            let guard = taken_at
                .map(|branch| format!(" if taken at {branch:#x}"))
                .unwrap_or_default();
            let signed = value as i32;
            let name = signed.to_string().replace('-', "neg");
            notes.suffixes.insert(pc, format!("_result_i32_{name}"));
            notes.comments.insert(
                pc,
                format!(
                    " /* eax = {value:#x} (i32 {signed}), writeback {:#x}{guard} */",
                    block.start
                ),
            );
        }
        Some(())
    }
}
