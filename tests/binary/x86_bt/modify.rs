use super::*;
use nirvana::ir::RunStatus;

const KINDS: [BitTestKind; 3] = [
    BitTestKind::Set,
    BitTestKind::Reset,
    BitTestKind::Complement,
];

#[test]
fn modifying_forms_decode_all_registers_widths_and_immediate_extensions() {
    for kind in KINDS {
        for width in [Width::U16, Width::U32, Width::U64] {
            for base in 0..16 {
                for index in 0..16 {
                    for immediate in [None, Some(255)] {
                        let bytes = operation_code(kind, width, base, index, immediate);
                        let decoded = x86::decode_at(&bytes, 0).unwrap();
                        let Operation::BitTest {
                            kind: actual,
                            base: register,
                            index: offset,
                        } = decoded.operation
                        else {
                            panic!()
                        };
                        assert_eq!(
                            (actual, register.index, register.width, register.shift),
                            (kind, base, width, 0)
                        );
                        assert_eq!(decoded.size as usize, bytes.len() - 1);
                        match offset {
                            Operand::Immediate(value) => assert_eq!(Some(value as u8), immediate),
                            Operand::Register(r) => {
                                assert_eq!((r.index, r.width, r.shift), (index, width, 0))
                            }
                            _ => panic!(),
                        }
                    }
                }
            }
            for prefix in [0xf0, 0xf2, 0xf3] {
                let mut bytes = vec![prefix];
                bytes.extend(operation_code(kind, width, 0, 1, None));
                assert!(x86::lift(&bytes, 0, 0).is_err());
            }
        }
    }
}

fn expected(kind: BitTestKind, width: Width, value: u64, index: u64) -> u64 {
    let bit = 1u64 << (index % u64::from(width.bits()));
    let low = match kind {
        BitTestKind::Set => value | bit,
        BitTestKind::Reset => value & !bit,
        BitTestKind::Complement => value ^ bit,
        BitTestKind::Test => unreachable!(),
    } & width.mask();
    if width == Width::U16 {
        value & !width.mask() | low
    } else {
        low
    }
}

#[test]
#[cfg(target_arch = "x86_64")]
fn native_updates_prior_cf_preserved_zf_and_one_step_state_match() {
    let mut comparisons = 0;
    for kind in KINDS {
        for width in [Width::U16, Width::U32, Width::U64] {
            for (high, (base, index_reg)) in [(0, 1), (8, 9), (15, 14)].into_iter().enumerate() {
                for offset in [0, 1, 15, 16, 31, 32, 63, 64, 255, u64::MAX] {
                    for value in [0, 1, u64::MAX, 0x123456789abcdef0, 0xffff_ffff_0000_0001] {
                        for form in 0..3 {
                            let alias = form == 1;
                            let value = if alias { offset } else { value };
                            let index = if alias { base } else { index_reg };
                            let count = (form == 2).then_some(offset as u8);
                            let bytes = operation_code(kind, width, base, index, count);
                            let program = x86::lift(&bytes, 0, 0).unwrap();
                            let used_offset = count.map_or(offset, u64::from);
                            for pattern in 0..4u64 {
                                let seed = 0xa86 | (pattern & 1) | ((pattern >> 1) << 6);
                                let mut registers: Vec<_> = (0..x86::REGISTER_COUNT)
                                    .map(|r| 0x8765432112345678u64 + r as u64)
                                    .collect();
                                registers[base as usize] = value;
                                registers[index_reg as usize] = offset;
                                registers[x86::CF] = pattern & 1;
                                registers[x86::ZF] = pattern >> 1;
                                let original = registers.clone();
                                let zero = program.run_with_memory(&registers, 0, &[], 0).unwrap();
                                assert_eq!(zero.status, RunStatus::Suspended);
                                assert_eq!(zero.state.registers, registers);
                                assert!(zero.state.trace.is_empty());
                                let run = program.run_with_memory(&registers, 0, &[], 1).unwrap();
                                assert_eq!(run.status, RunStatus::Suspended);
                                assert_eq!(run.state.trace, [0]);
                                assert_eq!(run.state.instruction, Some((bytes.len() - 1) as u64));
                                let (native_base, flags) = if form == 2 {
                                    immediate(kind, width, high, value, offset as u8, seed)
                                } else {
                                    let (v, i, f) = native_register(
                                        kind, width, high, alias, value, offset, seed,
                                    );
                                    assert_eq!(i, offset);
                                    (v, f)
                                };
                                assert_eq!(native_base, expected(kind, width, value, used_offset));
                                assert_eq!(run.state.registers[x86::CF], flags & 1);
                                assert_eq!(run.state.registers[x86::ZF], (flags >> 6) & 1);
                                for (r, &before) in original.iter().enumerate().take(16) {
                                    assert_eq!(
                                        run.state.registers[r],
                                        if r == base as usize {
                                            native_base
                                        } else {
                                            before
                                        },
                                        "{kind:?}/{width:?}/base{base}/offset{offset}/value{value}"
                                    );
                                }
                                comparisons += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    println!("{comparisons} native modifying-bit register/immediate and budget comparisons");
}

#[test]
fn modifying_forms_share_cf_zf_availability_and_reject_undefined_flag_reads() {
    for kind in KINDS {
        for width in [Width::U16, Width::U32, Width::U64] {
            for immediate in [None, Some(0), Some(255)] {
                for seeded in [false, true] {
                    for condition in 0..16 {
                        let mut bytes = if seeded { vec![0x39, 0xd2] } else { vec![] };
                        let mut op = operation_code(kind, width, 0, 1, immediate);
                        op.pop();
                        bytes.extend(op);
                        bytes.extend([0x70 | condition, 0, 0xc3]);
                        let expected = !matches!(condition,0..=1|8..=15)
                            && (seeded || !matches!(condition, 4..=7));
                        assert_eq!(
                            x86::lift(&bytes, 0, 0).is_ok(),
                            expected,
                            "{kind:?}/{width:?}/{condition}/{seeded}"
                        );
                    }
                }
            }
        }
    }
}
