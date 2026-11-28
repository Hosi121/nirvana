//! Shared count-instruction cases: encoding, aliases, flags and ordered faults.
use nirvana::ir::{AccessKind, RunStatus, Width};
use nirvana::x86::{self, Operand, Operation};

const WIDTHS: [Width; 3] = [Width::U16, Width::U32, Width::U64];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Population,
    Leading,
    Trailing,
}
const KINDS: [Kind; 3] = [Kind::Population, Kind::Leading, Kind::Trailing];
impl Kind {
    const fn opcode(self) -> u8 {
        match self {
            Self::Population => 0xb8,
            Self::Leading => 0xbd,
            Self::Trailing => 0xbc,
        }
    }
    #[cfg(target_arch = "x86_64")]
    fn supported(self) -> bool {
        match self {
            Self::Population => std::is_x86_feature_detected!("popcnt"),
            Self::Leading => std::is_x86_feature_detected!("lzcnt"),
            Self::Trailing => std::is_x86_feature_detected!("bmi1"),
        }
    }
}

fn code(kind: Kind, width: Width, destination: u8, source: u8, memory: bool) -> Vec<u8> {
    let mut bytes = vec![0xf3];
    if width == Width::U16 {
        bytes.push(0x66);
    }
    let rex =
        0x40 | if width == Width::U64 { 8 } else { 0 } | ((destination >> 3) << 2) | (source >> 3);
    if rex != 0x40 {
        bytes.push(rex);
    }
    bytes.extend([
        0x0f,
        kind.opcode(),
        if memory { 0x40 } else { 0xc0 } | ((destination & 7) << 3) | (source & 7),
    ]);
    if memory {
        if source & 7 == 4 {
            bytes.push(0x24);
        }
        bytes.push(0);
    }
    bytes.push(0xc3);
    bytes
}

#[test]
fn mandatory_prefix_widths_all_registers_memory_and_rex_precedence() {
    for kind in KINDS {
        for width in WIDTHS {
            for destination in 0..16 {
                for source in 0..16 {
                    for memory in [false, true] {
                        let bytes = code(kind, width, destination, source, memory);
                        let decoded = x86::decode_at(&bytes, 0).unwrap();
                        let (actual_kind, actual, operand) = match decoded.operation {
                            Operation::PopulationCount {
                                destination,
                                source,
                            } => (Kind::Population, destination, source),
                            Operation::ZeroCount {
                                leading,
                                destination,
                                source,
                            } => (
                                if leading {
                                    Kind::Leading
                                } else {
                                    Kind::Trailing
                                },
                                destination,
                                source,
                            ),
                            _ => panic!(),
                        };
                        assert_eq!(actual_kind, kind);
                        assert_eq!(
                            (actual.index, actual.width, actual.shift),
                            (destination, width, 0)
                        );
                        match operand {
                            Operand::Register(reg) => {
                                assert!(!memory);
                                assert_eq!((reg.index, reg.width, reg.shift), (source, width, 0));
                            }
                            Operand::Memory {
                                address,
                                width: actual,
                            } => {
                                assert!(memory);
                                assert_eq!(
                                    (actual, address.base, address.displacement),
                                    (width, Some(source), 0)
                                );
                            }
                            _ => panic!(),
                        }
                        assert_eq!(decoded.size as usize, bytes.len() - 1);
                        assert!(x86::lift(&bytes, 0, 0).is_ok());
                    }
                }
            }
        }
        let instruction =
            x86::decode_at(&[0x66, 0xf3, 0x48, 0x0f, kind.opcode(), 0xc0], 0).unwrap();
        let destination = match instruction.operation {
            Operation::PopulationCount { destination, .. }
            | Operation::ZeroCount { destination, .. } => destination,
            _ => panic!(),
        };
        assert_eq!(destination.width, Width::U64);
        for bytes in [
            vec![0x0f, kind.opcode(), 0xc0],
            vec![0xf2, 0x0f, kind.opcode(), 0xc0],
            vec![0xf0, 0xf3, 0x0f, kind.opcode(), 0x00],
            vec![0xf3, 0xf0, 0x0f, kind.opcode(), 0xc0],
            vec![0x48, 0xf3, 0x0f, kind.opcode(), 0xc0],
            vec![0xf3, 0x0f, kind.opcode()],
            vec![0xf3, 0x0f, kind.opcode(), 0x05, 0, 0, 0],
        ] {
            assert!(x86::decode_at(&bytes, 0).is_err(), "{bytes:02x?}");
        }
        let mut overlong = vec![0x66; 12];
        overlong.extend([0xf3, 0x0f, kind.opcode(), 0xc0]);
        assert!(x86::decode_at(&overlong, 0).is_err());
    }
    assert_eq!(
        x86::decode_at(&[0xf3, 0x90], 0).unwrap().operation,
        Operation::Nop
    );
    assert_eq!(
        x86::decode_at(&[0xf3, 0x0f, 0x1e, 0xfa], 0)
            .unwrap()
            .operation,
        Operation::Nop
    );
}

#[cfg(target_arch = "x86_64")]
fn native(
    kind: Kind,
    width: Width,
    form: usize,
    initial: u64,
    source: u64,
    seed: u64,
) -> (u64, u64) {
    use std::arch::asm;
    let mut value = initial;
    let flags: u64;
    macro_rules! instruction {
        ($op:literal) => {
            unsafe {
                asm!("push {seed}", "popfq", $op, "pushfq", "pop {flags}", "cld",
                    seed=in(reg)seed, value=inout(reg)value, source=in(reg)source,
                    flags=lateout(reg)flags);
            }
        };
    }
    // Alias forms still consume the independent source operand in the asm
    // comment so every form shares the same compiler register constraints.
    match (kind, width, form) {
        (Kind::Population, Width::U16, 0) => instruction!("popcnt {value:x}, {source:x}"),
        (Kind::Population, Width::U32, 0) => instruction!("popcnt {value:e}, {source:e}"),
        (Kind::Population, Width::U64, 0) => instruction!("popcnt {value}, {source}"),
        (Kind::Population, Width::U16, 1) => {
            instruction!("popcnt {value:x}, {value:x} /* {source} */")
        }
        (Kind::Population, Width::U32, 1) => {
            instruction!("popcnt {value:e}, {value:e} /* {source} */")
        }
        (Kind::Population, Width::U64, 1) => instruction!("popcnt {value}, {value} /* {source} */"),
        (Kind::Population, Width::U16, 2) => instruction!("popcnt {value:x}, word ptr [{source}]"),
        (Kind::Population, Width::U32, 2) => instruction!("popcnt {value:e}, dword ptr [{source}]"),
        (Kind::Population, Width::U64, 2) => instruction!("popcnt {value}, qword ptr [{source}]"),
        (Kind::Population, Width::U16, 3) => {
            instruction!("popcnt {value:x}, word ptr [{value}] /* {source} */")
        }
        (Kind::Population, Width::U32, 3) => {
            instruction!("popcnt {value:e}, dword ptr [{value}] /* {source} */")
        }
        (Kind::Population, Width::U64, 3) => {
            instruction!("popcnt {value}, qword ptr [{value}] /* {source} */")
        }
        (Kind::Leading, Width::U16, 0) => instruction!("lzcnt {value:x}, {source:x}"),
        (Kind::Leading, Width::U32, 0) => instruction!("lzcnt {value:e}, {source:e}"),
        (Kind::Leading, Width::U64, 0) => instruction!("lzcnt {value}, {source}"),
        (Kind::Leading, Width::U16, 1) => instruction!("lzcnt {value:x}, {value:x} /* {source} */"),
        (Kind::Leading, Width::U32, 1) => instruction!("lzcnt {value:e}, {value:e} /* {source} */"),
        (Kind::Leading, Width::U64, 1) => instruction!("lzcnt {value}, {value} /* {source} */"),
        (Kind::Leading, Width::U16, 2) => instruction!("lzcnt {value:x}, word ptr [{source}]"),
        (Kind::Leading, Width::U32, 2) => instruction!("lzcnt {value:e}, dword ptr [{source}]"),
        (Kind::Leading, Width::U64, 2) => instruction!("lzcnt {value}, qword ptr [{source}]"),
        (Kind::Leading, Width::U16, 3) => {
            instruction!("lzcnt {value:x}, word ptr [{value}] /* {source} */")
        }
        (Kind::Leading, Width::U32, 3) => {
            instruction!("lzcnt {value:e}, dword ptr [{value}] /* {source} */")
        }
        (Kind::Leading, Width::U64, 3) => {
            instruction!("lzcnt {value}, qword ptr [{value}] /* {source} */")
        }
        (Kind::Trailing, Width::U16, 0) => instruction!("tzcnt {value:x}, {source:x}"),
        (Kind::Trailing, Width::U32, 0) => instruction!("tzcnt {value:e}, {source:e}"),
        (Kind::Trailing, Width::U64, 0) => instruction!("tzcnt {value}, {source}"),
        (Kind::Trailing, Width::U16, 1) => {
            instruction!("tzcnt {value:x}, {value:x} /* {source} */")
        }
        (Kind::Trailing, Width::U32, 1) => {
            instruction!("tzcnt {value:e}, {value:e} /* {source} */")
        }
        (Kind::Trailing, Width::U64, 1) => instruction!("tzcnt {value}, {value} /* {source} */"),
        (Kind::Trailing, Width::U16, 2) => instruction!("tzcnt {value:x}, word ptr [{source}]"),
        (Kind::Trailing, Width::U32, 2) => instruction!("tzcnt {value:e}, dword ptr [{source}]"),
        (Kind::Trailing, Width::U64, 2) => instruction!("tzcnt {value}, qword ptr [{source}]"),
        (Kind::Trailing, Width::U16, 3) => {
            instruction!("tzcnt {value:x}, word ptr [{value}] /* {source} */")
        }
        (Kind::Trailing, Width::U32, 3) => {
            instruction!("tzcnt {value:e}, dword ptr [{value}] /* {source} */")
        }
        (Kind::Trailing, Width::U64, 3) => {
            instruction!("tzcnt {value}, qword ptr [{value}] /* {source} */")
        }
        _ => unreachable!(),
    }
    (value, flags)
}

#[test]
#[cfg(target_arch = "x86_64")]
fn hardware_matches_partial_destinations_aliases_unaligned_reads_and_flags() {
    let mut values = vec![0, u64::MAX, 0xaaaa_aaaa_aaaa_aaaa, 0x5555_5555_5555_5555];
    for bit in 0..64 {
        values.extend([1u64 << bit, (1u64 << bit) - 1]);
    }
    for kind in KINDS {
        if !kind.supported() {
            eprintln!("skip unsupported host feature {kind:?}");
            continue;
        }
        let mut comparisons = 0;
        for width in WIDTHS {
            for destination in [0, 8, 15] {
                for form in 0..4 {
                    let alias = form & 1 != 0;
                    let memory = form >= 2;
                    let source = if alias { destination } else { destination ^ 1 };
                    let bytes = code(kind, width, destination, source, memory);
                    let program = x86::lift(&bytes, 0, 0).unwrap();
                    for &input in &values {
                        for offset in [0, 1, 7] {
                            let mut ram = [0x5a; 24];
                            ram[offset..offset + 8].copy_from_slice(&input.to_le_bytes());
                            let origin = ram.as_ptr() as u64;
                            let source_value = if memory {
                                origin + offset as u64
                            } else {
                                input
                            };
                            for seed in [0x202u64, 0xed7] {
                                let mut registers: Vec<_> = (0..x86::REGISTER_COUNT)
                                    .map(|i| 0xfedc_ba98_7654_3210u64.wrapping_add(i as u64))
                                    .collect();
                                registers[destination as usize] = if alias {
                                    source_value
                                } else {
                                    input.rotate_left(13)
                                };
                                registers[source as usize] = source_value;
                                registers[x86::DF] = (seed >> 10) & 1;
                                let initial = registers[destination as usize];
                                let report = program
                                    .run_with_memory(&registers, origin, &ram, 1)
                                    .unwrap();
                                let (expected, flags) =
                                    native(kind, width, form, initial, source_value, seed);
                                assert_eq!(
                                    report.state.registers[destination as usize], expected,
                                    "{width:?} form={form} input={input:#x}"
                                );
                                for (flag, bit) in [
                                    (x86::CF, 0),
                                    (x86::PF, 2),
                                    (x86::ZF, 6),
                                    (x86::SF, 7),
                                    (x86::OF, 11),
                                    (x86::DF, 10),
                                ]
                                .into_iter()
                                .filter(|(flag, _)| {
                                    kind == Kind::Population
                                        || [x86::CF, x86::ZF, x86::DF].contains(flag)
                                }) {
                                    assert_eq!(
                                        report.state.registers[flag],
                                        (flags >> bit) & 1,
                                        "{width:?} flag={flag} input={input:#x}"
                                    );
                                }
                                for (reg, &prior) in registers.iter().enumerate().take(16) {
                                    if reg != destination as usize {
                                        assert_eq!(report.state.registers[reg], prior);
                                    }
                                }
                                assert_eq!(report.state.memory, ram);
                                assert_eq!(report.state.trace, [0]);
                                assert_eq!(
                                    report.state.instruction,
                                    Some((bytes.len() - 1) as u64)
                                );
                                comparisons += 1;
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(comparisons, 28512);
        println!("{comparisons} native {kind:?} value/flag/memory comparisons");
    }
}

#[test]
fn fault_and_zero_budget_preserve_the_uncommitted_instruction_state() {
    for kind in KINDS {
        for width in WIDTHS {
            for alias in [false, true] {
                let source = if alias { 8 } else { 9 };
                let program = x86::lift(&code(kind, width, 8, source, true), 0, 0).unwrap();
                for address in [4095, 4096 + 33 - width.bytes() as u64, u64::MAX] {
                    let mut registers = vec![0xa5a5_5a5a_f0f0_0f0f; x86::REGISTER_COUNT];
                    registers[source as usize] = address;
                    for limit in [0, 1, 2] {
                        let report = program
                            .run_with_memory(&registers, 4096, &[0x37; 32], limit)
                            .unwrap();
                        if limit != 0 {
                            assert!(
                                matches!(report.status, RunStatus::Fault(f) if f.address == address && f.access == AccessKind::Read && f.width == width.into())
                            );
                        }
                        assert_eq!(report.state.instruction, Some(0));
                        assert_eq!(report.state.registers, registers);
                        assert_eq!(report.state.memory, [0x37; 32]);
                    }
                }
                for condition in 0..16 {
                    let mut bytes = code(kind, width, 8, source, true);
                    bytes.pop();
                    bytes.extend([0x70 | condition, 0, 0xc3]);
                    let defined =
                        kind == Kind::Population || [2, 3, 4, 5, 6, 7].contains(&condition);
                    assert_eq!(
                        x86::lift(&bytes, 0, 0).is_ok(),
                        defined,
                        "{kind:?} condition {condition}"
                    );
                }
            }
        }
    }
}
