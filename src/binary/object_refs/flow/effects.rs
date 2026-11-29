//! Cache GPR clobbers from executable lowering. Reference-only calls and divides
//! supply their own architectural/ABI effects; unavailable lowering forgets all.
use crate::binary::x86::{self, DecodedInstruction, Operation};
use crate::model::ir::{Place, Width};

pub(super) fn writes(instruction: DecodedInstruction) -> u16 {
    match instruction.operation {
        Operation::Call(_) | Operation::IndirectCall(_) => [
            x86::RAX,
            x86::RCX,
            x86::RDX,
            x86::RSI,
            x86::RDI,
            8,
            9,
            10,
            11,
        ]
        .into_iter()
        .fold(0, |mask, reg| mask | (1 << reg)),
        Operation::Divide { source, .. } => {
            (1 << x86::RAX)
                | if source.width() == Some(Width::U8) {
                    0
                } else {
                    1 << x86::RDX
                }
        }
        _ => x86::lift_instruction(instruction).map_or(u16::MAX, |ir| {
            ir.assignments.iter().fold(0, |mask, assignment| {
                if let Place::Register(reg) = assignment.destination
                    && reg.0 < 16
                {
                    mask | (1 << reg.0)
                } else {
                    mask
                }
            })
        }),
    }
}
