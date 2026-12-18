//! Legacy SSE integer operations shared by ordinary and module execution.
//!
//! XMM0..15 occupy pairs of 64-bit registers at 32..63. Scratch registers
//! 64..68 are private to an instruction. The caller must charge its instruction
//! budget and check `memory` in full, including alignment, BEFORE executing any
//! assignment. Ordinary lifting embeds that check with `into_checked_core`.
//! In particular, two U64 stores are one guarded vector store.
//! This models ordinary contiguous RAM, not MMIO or concurrent memory.

use super::{Addressing, DecodeError};
use crate::model::ir::{AccessKind, Assignment, BinaryOp, Expr, Place, Reg, Width};

mod lanes;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VectorMemory {
    pub address: Expr,
    pub width: u32,
    pub access: AccessKind,
    pub alignment: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VectorInstruction {
    pub address: u64,
    pub size: u32,
    pub assignments: Vec<Assignment>,
    pub memory: Option<VectorMemory>,
}

impl VectorInstruction {
    /// Preserve one machine step and check the full access before any scratch,
    /// architectural register or RAM assignment can commit.
    pub(crate) fn into_checked_core(
        mut self,
    ) -> Result<crate::model::ir::IrInstruction, DecodeError> {
        use crate::model::ir::{AccessSize, Control, IrInstruction, MemoryCheck};
        let address = self.address;
        let error = || DecodeError {
            address,
            reason: "invalid vector preflight contract".into(),
        };
        if self.size == 0 || self.size > 15 {
            return Err(error());
        }
        if let Some(memory) = &self.memory {
            let width = AccessSize::new(memory.width).ok_or_else(error)?;
            let check =
                MemoryCheck::new(width, memory.alignment, memory.access).ok_or_else(error)?;
            let first = self.assignments.first_mut().ok_or_else(error)?;
            if first.destination != Place::Register(Reg(ADDRESS)) || first.value != memory.address {
                return Err(error());
            }
            first.value = Expr::check_memory(first.value.clone(), check);
        }
        Ok(IrInstruction {
            address: self.address,
            size: self.size,
            assignments: self.assignments,
            control: Control::Next,
        })
    }
}

const ADDRESS: usize = 64;
const SOURCE_LOW: usize = 65;
const SOURCE_HIGH: usize = 66;
const RESULT_LOW: usize = 67;
const RESULT_HIGH: usize = 68;

fn r(index: usize) -> Expr {
    Expr::Register(Reg(index))
}

fn add(left: Expr, right: Expr) -> Expr {
    Expr::binary(BinaryOp::Add, left, right)
}

fn lane(register: u8, high: bool) -> usize {
    32 + usize::from(register) * 2 + usize::from(high)
}

fn assign(register: usize, value: Expr) -> Assignment {
    Assignment {
        destination: Place::Register(Reg(register)),
        value,
    }
}

#[derive(Clone, Copy)]
enum Source {
    Register(u8),
    Memory(Addressing),
}

#[derive(Clone, Copy)]
enum Operation {
    Move { store: bool, alignment: u32 },
    Xor,
    AddQuadwords,
    Unpack { bits: u8, high: bool },
    MoveScalar { store: bool, width: Width },
    MoveLowQuadword { store: bool },
    MoveHalf { high: bool },
    ShiftImmediate,
    ShuffleDwords,
}

struct Decoder<'a> {
    bytes: &'a [u8],
    address: u64,
    pos: usize,
    rex: u8,
}

impl Decoder<'_> {
    fn error(&self, reason: impl Into<String>) -> DecodeError {
        DecodeError {
            address: self.address,
            reason: reason.into(),
        }
    }

    fn byte(&mut self) -> Result<u8, DecodeError> {
        if self.pos >= 15 {
            return Err(self.error("instruction exceeds 15 bytes"));
        }
        let byte = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| self.error("truncated vector instruction"))?;
        self.pos += 1;
        Ok(byte)
    }

    fn signed(&mut self, size: usize) -> Result<i64, DecodeError> {
        let mut value = 0_u64;
        for shift in 0..size {
            value |= u64::from(self.byte()?) << (shift * 8);
        }
        Ok(((value << (64 - size * 8)) as i64) >> (64 - size * 8))
    }

    fn operation(&mut self) -> Result<Operation, DecodeError> {
        // Deliberately accept one mandatory prefix and one optional REX in
        // architectural order. Redundant/conflicting/segment/address/LOCK
        // prefixes stay unsupported instead of changing instruction identity.
        let mut opcode = self.byte()?;
        let mandatory = if matches!(opcode, 0x66 | 0xf3) {
            let prefix = opcode;
            opcode = self.byte()?;
            Some(prefix)
        } else {
            None
        };
        if (0x40..=0x4f).contains(&opcode) {
            self.rex = opcode & 15;
            opcode = self.byte()?;
        }
        if opcode != 0x0f {
            return Err(self.error("unsupported vector opcode or prefix sequence"));
        }
        let opcode = self.byte()?;
        match (mandatory, opcode) {
            (None, 0x10 | 0x11) => Ok(Operation::Move {
                store: opcode == 0x11,
                alignment: 1,
            }),
            (None, 0x28 | 0x29) => Ok(Operation::Move {
                store: opcode == 0x29,
                alignment: 16,
            }),
            (Some(0x66), 0x6f | 0x7f) => Ok(Operation::Move {
                store: opcode == 0x7f,
                alignment: 16,
            }),
            (Some(0xf3), 0x6f | 0x7f) => Ok(Operation::Move {
                store: opcode == 0x7f,
                alignment: 1,
            }),
            (None, 0x57) | (Some(0x66), 0xef) => Ok(Operation::Xor),
            (Some(0x66), opcode @ (0x60..=0x62 | 0x68..=0x6a | 0x6c | 0x6d)) => {
                Ok(Operation::Unpack {
                    bits: match opcode {
                        0x60 | 0x68 => 8,
                        0x61 | 0x69 => 16,
                        0x62 | 0x6a => 32,
                        _ => 64,
                    },
                    high: matches!(opcode, 0x68..=0x6a | 0x6d),
                })
            }
            (Some(0x66), 0xd4) => Ok(Operation::AddQuadwords),
            (Some(0x66), 0x73) => Ok(Operation::ShiftImmediate),
            (Some(0x66), 0x70) => Ok(Operation::ShuffleDwords),
            (Some(0xf3), 0x7e) => Ok(Operation::MoveLowQuadword { store: false }),
            (Some(0x66), 0xd6) => Ok(Operation::MoveLowQuadword { store: true }),
            (Some(0x66), opcode @ (0x6e | 0x7e)) => Ok(Operation::MoveScalar {
                store: opcode == 0x7e,
                width: if self.rex & 8 != 0 {
                    Width::U64
                } else {
                    Width::U32
                },
            }),
            // Register forms are MOVHLPS/MOVLHPS; memory forms are MOVLPS/MOVHPS.
            (None, opcode @ (0x12 | 0x16)) => Ok(Operation::MoveHalf {
                high: opcode == 0x16,
            }),
            _ => Err(self.error("unsupported vector opcode or mandatory prefix")),
        }
    }

    fn modrm(&mut self) -> Result<(u8, Source), DecodeError> {
        let byte = self.byte()?;
        let mode = byte >> 6;
        let register = ((byte >> 3) & 7) | ((self.rex & 4) << 1);
        let rm = byte & 7;
        if mode == 3 {
            return Ok((register, Source::Register(rm | ((self.rex & 1) << 3))));
        }
        let mut address = Addressing {
            base: None,
            index: None,
            scale: 1,
            displacement: 0,
            rip_relative: false,
        };
        if rm == 4 {
            let sib = self.byte()?;
            let index = (sib >> 3) & 7;
            let base = sib & 7;
            address.scale = 1 << (sib >> 6);
            if index != 4 || self.rex & 2 != 0 {
                address.index = Some(index | ((self.rex & 2) << 2));
            }
            if mode == 0 && base == 5 {
                address.displacement = self.signed(4)?;
            } else {
                address.base = Some(base | ((self.rex & 1) << 3));
            }
        } else if mode == 0 && rm == 5 {
            address.rip_relative = true;
            address.displacement = self.signed(4)?;
        } else {
            address.base = Some(rm | ((self.rex & 1) << 3));
        }
        match mode {
            1 => address.displacement = self.signed(1)?,
            2 => address.displacement = self.signed(4)?,
            _ => {}
        }
        Ok((register, Source::Memory(address)))
    }
}

fn address_expr(address: Addressing, next: u64) -> Expr {
    let mut value = Expr::Const(address.displacement as u64);
    if address.rip_relative {
        value = add(value, Expr::Const(next));
    }
    if let Some(base) = address.base {
        value = add(value, r(usize::from(base)));
    }
    if let Some(index) = address.index {
        value = add(
            value,
            Expr::binary(
                BinaryOp::Mul,
                r(usize::from(index)),
                Expr::Const(u64::from(address.scale)),
            ),
        );
    }
    value
}

/// Decode and lift one supported legacy SSE instruction at `address`.
///
/// This does not change `decode_at` or `decode_reference_at`. Supported forms
/// are PXOR/XORPS, MOVAPS/UPS/DQA/DQU (register or m128), PUNPCKL/H{BW,WD,DQ,QDQ} (register
/// or m128), MOVD/MOVQ between GPR/m32/m64 and XMM, MOVQ between XMM/m64 and XMM,
/// MOVLPS/MOVHPS from m64, and register MOVHLPS/MOVLHPS. PADDQ (register
/// or m128), register PSHUFD and immediate PSRLQ/PSRLDQ use explicit 64-bit lanes.
/// Shifts saturate at the vector/lane width. Legacy XOR/unpack/PADDQ
/// memory operands, MOVAPS, and MOVDQA require 16-byte alignment. Other SIMD,
/// VEX/EVEX, memory PSHUFD, and redundant prefixes return `DecodeError`.
pub fn decode_vector_at(bytes: &[u8], address: u64) -> Result<VectorInstruction, DecodeError> {
    let mut decoder = Decoder {
        bytes,
        address,
        pos: 0,
        rex: 0,
    };
    let operation = decoder.operation()?;
    let (register, source) = decoder.modrm()?;
    if matches!(
        operation,
        Operation::ShuffleDwords | Operation::ShiftImmediate
    ) && !matches!(source, Source::Register(_))
    {
        return Err(decoder.error("vector operation requires a register operand"));
    }
    let immediate = if matches!(
        operation,
        Operation::ShiftImmediate | Operation::ShuffleDwords
    ) {
        Some(decoder.byte()?)
    } else {
        None
    };
    let next = address
        .checked_add(decoder.pos as u64)
        .ok_or_else(|| decoder.error("address overflow"))?;
    let mut instruction = VectorInstruction {
        address,
        size: decoder.pos as u32,
        assignments: Vec::new(),
        memory: None,
    };
    if let Source::Register(operand) = source {
        let result = match operation {
            Operation::ShiftImmediate => {
                if decoder.rex & 4 != 0 {
                    return Err(decoder.error("extended opcode group is unsupported"));
                }
                match register {
                    2 => Some((operand, lanes::shift_quadwords(operand, immediate.unwrap()))),
                    3 => Some((operand, lanes::shift_bytes(operand, immediate.unwrap()))),
                    _ => return Err(decoder.error("unsupported packed shift group")),
                }
            }
            Operation::ShuffleDwords => {
                Some((register, lanes::shuffle_dwords(operand, immediate.unwrap())))
            }
            _ => None,
        };
        if let Some((destination, (low, high))) = result {
            commit(&mut instruction.assignments, destination, low, high);
            return Ok(instruction);
        }
    }
    if matches!(
        operation,
        Operation::MoveScalar { store: true, .. } | Operation::MoveLowQuadword { store: true }
    ) {
        let width = match operation {
            Operation::MoveScalar { width, .. } => width,
            _ => Width::U64,
        };
        let value = Expr::binary(
            BinaryOp::And,
            r(lane(register, false)),
            Expr::Const(width.mask()),
        );
        match source {
            Source::Register(destination) => {
                if matches!(operation, Operation::MoveScalar { .. }) {
                    instruction
                        .assignments
                        .push(assign(usize::from(destination), value));
                } else {
                    commit(
                        &mut instruction.assignments,
                        destination,
                        value,
                        Expr::Const(0),
                    );
                }
            }
            Source::Memory(memory) => {
                let address = address_expr(memory, next);
                instruction.memory = Some(VectorMemory {
                    address: address.clone(),
                    width: width.bytes() as u32,
                    access: AccessKind::Write,
                    alignment: 1,
                });
                instruction.assignments.extend([
                    assign(ADDRESS, address),
                    Assignment {
                        destination: Place::Memory {
                            address: r(ADDRESS),
                            width,
                        },
                        value,
                    },
                ]);
            }
        }
        return Ok(instruction);
    }
    if let Operation::Move {
        store: true,
        alignment,
    } = operation
    {
        match source {
            Source::Register(destination) => {
                commit(
                    &mut instruction.assignments,
                    destination,
                    r(lane(register, false)),
                    r(lane(register, true)),
                );
            }
            Source::Memory(memory) => {
                let address = address_expr(memory, next);
                instruction.memory = Some(VectorMemory {
                    address: address.clone(),
                    width: 16,
                    access: AccessKind::Write,
                    alignment,
                });
                instruction.assignments.extend([
                    assign(ADDRESS, address),
                    assign(SOURCE_LOW, r(lane(register, false))),
                    assign(SOURCE_HIGH, r(lane(register, true))),
                    Assignment {
                        destination: Place::Memory {
                            address: r(ADDRESS),
                            width: Width::U64,
                        },
                        value: r(SOURCE_LOW),
                    },
                    Assignment {
                        destination: Place::Memory {
                            address: add(r(ADDRESS), Expr::Const(8)),
                            width: Width::U64,
                        },
                        value: r(SOURCE_HIGH),
                    },
                ]);
            }
        }
        return Ok(instruction);
    }
    let (source_low, source_high) = match source {
        Source::Register(source) => {
            if let Operation::MoveScalar { width, .. } = operation {
                (
                    Expr::binary(
                        BinaryOp::And,
                        r(usize::from(source)),
                        Expr::Const(width.mask()),
                    ),
                    Expr::Const(0),
                )
            } else {
                (r(lane(source, false)), r(lane(source, true)))
            }
        }
        Source::Memory(memory) => {
            let (width, alignment) = match operation {
                Operation::Move { alignment, .. } => (16, alignment),
                Operation::MoveHalf { .. } | Operation::MoveLowQuadword { .. } => (8, 1),
                Operation::MoveScalar { width, .. } => (width.bytes() as u32, 1),
                Operation::AddQuadwords | Operation::Xor | Operation::Unpack { .. } => (16, 16),
                Operation::ShiftImmediate | Operation::ShuffleDwords => unreachable!(),
            };
            let address = address_expr(memory, next);
            instruction.memory = Some(VectorMemory {
                address: address.clone(),
                width,
                access: AccessKind::Read,
                alignment,
            });
            instruction.assignments.extend([
                assign(ADDRESS, address),
                assign(
                    SOURCE_LOW,
                    Expr::load(r(ADDRESS), if width == 4 { Width::U32 } else { Width::U64 }),
                ),
            ]);
            if width == 16 {
                instruction.assignments.push(assign(
                    SOURCE_HIGH,
                    Expr::load(add(r(ADDRESS), Expr::Const(8)), Width::U64),
                ));
            }
            (r(SOURCE_LOW), r(SOURCE_HIGH))
        }
    };
    let (low, high) = match operation {
        Operation::Move { .. } => (source_low, source_high),
        Operation::MoveLowQuadword { store: false }
        | Operation::MoveScalar { store: false, .. } => (source_low, Expr::Const(0)),
        Operation::Xor => (
            Expr::binary(BinaryOp::Xor, r(lane(register, false)), source_low),
            Expr::binary(BinaryOp::Xor, r(lane(register, true)), source_high),
        ),
        Operation::Unpack { bits, high } => lanes::unpack(
            r(lane(register, high)),
            if high { source_high } else { source_low },
            bits,
        ),
        Operation::MoveHalf { high: true } => (r(lane(register, false)), source_low),
        Operation::MoveHalf { high: false } => (
            if matches!(source, Source::Register(_)) {
                source_high
            } else {
                source_low
            },
            r(lane(register, true)),
        ),
        Operation::AddQuadwords => (
            add(r(lane(register, false)), source_low),
            add(r(lane(register, true)), source_high),
        ),
        Operation::MoveScalar { store: true, .. }
        | Operation::MoveLowQuadword { store: true }
        | Operation::ShiftImmediate
        | Operation::ShuffleDwords => unreachable!(),
    };
    commit(&mut instruction.assignments, register, low, high);
    Ok(instruction)
}

fn commit(assignments: &mut Vec<Assignment>, register: u8, low: Expr, high: Expr) {
    // Compute both outputs before either architectural lane is overwritten.
    // This also handles aliased PUNPCKLQDQ and source=destination correctly.
    assignments.extend([
        assign(RESULT_LOW, low),
        assign(RESULT_HIGH, high),
        assign(lane(register, false), r(RESULT_LOW)),
        assign(lane(register, true), r(RESULT_HIGH)),
    ]);
}
