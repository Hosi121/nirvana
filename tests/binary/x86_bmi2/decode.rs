use super::*;
#[test]
fn scalar_vex_register_banks_widths_and_memory_operands_decode_independently() {
    for kind in KINDS {
        for width in WIDTHS {
            for destination in 0..16 {
                for extra in 0..16 {
                    for source in 0..16 {
                        for memory in [false, true] {
                            let bytes = code(kind, width, destination, extra, source, memory);
                            let decoded = x86::decode_at(&bytes, 0x1000).unwrap();
                            assert_eq!(decoded.size as usize, bytes.len() - 1);
                            let (dest, other, operand) = match decoded.operation {
                                Operation::Mulx { high, low, source } => {
                                    assert_eq!(kind, Kind::Mulx);
                                    (high, low, source)
                                }
                                Operation::ShiftWithoutFlags {
                                    kind: shift,
                                    destination,
                                    source,
                                    count,
                                } => {
                                    assert_eq!(
                                        shift,
                                        match kind {
                                            Kind::Shlx => Shift::Left,
                                            Kind::Shrx => Shift::Right,
                                            Kind::Sarx => Shift::ArithmeticRight,
                                            _ => panic!(),
                                        }
                                    );
                                    (destination, count, source)
                                }
                                Operation::ZeroHighBits {
                                    destination,
                                    source,
                                    index,
                                } => {
                                    assert_eq!(kind, Kind::Bzhi);
                                    (destination, index, source)
                                }
                                _ => panic!(),
                            };
                            assert_eq!(
                                (dest.index, dest.width, dest.shift),
                                (destination, width, 0)
                            );
                            assert_eq!((other.index, other.width, other.shift), (extra, width, 0));
                            match operand {
                                Operand::Register(r) => {
                                    assert!(!memory);
                                    assert_eq!((r.index, r.width, r.shift), (source, width, 0));
                                }
                                Operand::Memory {
                                    address,
                                    width: actual,
                                } => {
                                    assert!(memory);
                                    assert_eq!(
                                        (
                                            address.base,
                                            address.index,
                                            address.scale,
                                            address.displacement,
                                            address.rip_relative,
                                            actual
                                        ),
                                        (Some(source), None, 1, 0, false, width)
                                    );
                                }
                                _ => panic!(),
                            }
                        }
                    }
                }
            }
        }
    }
    let i = x86::decode_at(&[0xc4, 0x02, 0xe3, 0xf7, 0x54, 0xcc, 0xe0], 0).unwrap();
    let Operation::ShiftWithoutFlags {
        destination,
        source: Operand::Memory { address, width },
        count,
        ..
    } = i.operation
    else {
        panic!()
    };
    assert_eq!(
        (
            destination.index,
            count.index,
            width,
            address.base,
            address.index,
            address.scale,
            address.displacement
        ),
        (10, 3, Width::U64, Some(12), Some(9), 8, -32)
    );
}
#[test]
fn rip_relative_reads_use_the_end_of_the_entire_vex_instruction() {
    for width in WIDTHS {
        let mut bytes = vec![
            0xc4,
            0xe2,
            if width == Width::U64 { 0xfb } else { 0x7b },
            0xf7,
            0x05,
            0xf0,
            0xff,
            0xff,
            0xff,
            0xc3,
        ];
        let decoded = x86::decode_at(&bytes, 0x1000).unwrap();
        assert_eq!(decoded.size, 9);
        let Operation::ShiftWithoutFlags {
            source: Operand::Memory { address, .. },
            ..
        } = decoded.operation
        else {
            panic!()
        };
        assert!(address.rip_relative);
        let mut memory = [0u8; 32];
        memory[9..17].copy_from_slice(&0xfedc_ba98_7654_3210u64.to_le_bytes());
        let mut r = input(0);
        r[0] = 0;
        let actual = x86::lift(&bytes, 0x1000, 0x1000)
            .unwrap()
            .run_with_memory(&r, 0xff0, &memory, 2)
            .unwrap();
        assert_eq!(
            actual.status,
            RunStatus::Returned(0xfedc_ba98_7654_3210 & width.mask())
        );
        bytes.pop();
        assert!(x86::decode_at(&bytes[..8], 0).is_err());
    }
}
#[test]
fn unsupported_maps_lengths_prefixes_and_incomplete_operands_are_rejected() {
    let valid = code(Kind::Mulx, Width::U64, 8, 9, 0, false);
    for end in 0..5 {
        assert!(x86::decode_at(&valid[..end], 0).is_err());
    }
    for prefix in [0x66, 0x40, 0x48, 0xf0, 0xf2, 0xf3, 0x67, 0x3e] {
        let mut bytes = vec![prefix];
        bytes.extend_from_slice(&valid);
        assert!(x86::decode_at(&bytes, 0).is_err(), "{prefix:x}");
    }
    for (byte, mask) in [(1, 1), (1, 3), (2, 4)] {
        let mut bytes = valid.clone();
        if byte == 1 {
            bytes[1] = (bytes[1] & !31) | mask;
        } else {
            bytes[2] |= mask;
        }
        assert!(x86::decode_at(&bytes, 0).is_err());
    }
    for (opcode, prefix) in [
        (0xf6, 0),
        (0xf6, 1),
        (0xf6, 2),
        (0xf7, 0),
        (0xf5, 1),
        (0xf5, 2),
        (0xf5, 3),
    ] {
        let mut bytes = valid.clone();
        bytes[3] = opcode;
        bytes[2] = (bytes[2] & !3) | prefix;
        assert!(x86::decode_at(&bytes, 0).is_err());
    }
    assert!(x86::decode_at(&valid, u64::MAX - 3).is_err());
}
