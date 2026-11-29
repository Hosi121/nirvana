use super::*;

#[test]
fn full_products_snapshot_every_operand_before_both_destination_writes() {
    for width in WIDTHS {
        for high in [0, 2, 8, 15] {
            for low in [0, 2, 8, 15] {
                for source in [0, 2, 8, 15] {
                    let p = x86::lift(&code(Kind::Mulx, width, high, low, source, false), 0, 0)
                        .unwrap();
                    for left in VALUES {
                        for right in VALUES {
                            for pattern in [0, 31, 42] {
                                let mut r = input(pattern);
                                r[x86::RDX] = left;
                                r[source as usize] = right;
                                let expect =
                                    expected(Kind::Mulx, width, high, low, r[source as usize], &r);
                                let actual = p.run_with_memory(&r, 0, &[], 2).unwrap();
                                assert_arch(Kind::Mulx, &actual.state.registers, &expect);
                                assert_eq!(actual.status, RunStatus::Returned(expect[0]));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn masked_shifts_and_low_byte_masks_cover_aliases_large_counts_and_zero_extension() {
    for kind in [Kind::Shlx, Kind::Shrx, Kind::Sarx, Kind::Bzhi] {
        for width in WIDTHS {
            for destination in [0, 1, 8, 15] {
                for extra in [0, 1, 8, 15] {
                    for source in [0, 1, 8, 15] {
                        let p =
                            x86::lift(&code(kind, width, destination, extra, source, false), 0, 0)
                                .unwrap();
                        for value in VALUES {
                            for count in [0, 1, 31, 32, 63, 64, 65, 255, 256, u64::MAX] {
                                for pattern in [0, 31, 42] {
                                    let mut r = input(pattern);
                                    r[source as usize] = value;
                                    r[extra as usize] = count;
                                    let expect = expected(
                                        kind,
                                        width,
                                        destination,
                                        extra,
                                        r[source as usize],
                                        &r,
                                    );
                                    let actual = p.run_with_memory(&r, 0, &[], 2).unwrap();
                                    assert_arch(kind, &actual.state.registers, &expect);
                                    assert_eq!(actual.status, RunStatus::Returned(expect[0]));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn memory_sources_read_once_before_any_architectural_write_or_flag_change() {
    for kind in KINDS {
        for width in WIDTHS {
            for destination in [0, 2, 8] {
                for extra in [0, 2, 8] {
                    for base in [0, 2, 8] {
                        let p = x86::lift(&code(kind, width, destination, extra, base, true), 0, 0)
                            .unwrap();
                        assert_eq!(
                            p.instructions()[0]
                                .assignments
                                .iter()
                                .map(|a| loads(&a.value))
                                .sum::<usize>(),
                            1
                        );
                        for address in [4095, 4096, 4097, 4104, 4108, 4111, u64::MAX - 3] {
                            let mut r = input(42);
                            r[base as usize] = address;
                            let memory = [0xa5; 16];
                            let actual = p.run_with_memory(&r, 4096, &memory, 2).unwrap();
                            let offset = address
                                .checked_sub(4096)
                                .filter(|o| *o <= 16 - width.bytes() as u64);
                            if let Some(offset) = offset {
                                let mut data = [0; 8];
                                data[..width.bytes()].copy_from_slice(
                                    &memory[offset as usize..offset as usize + width.bytes()],
                                );
                                let expect = expected(
                                    kind,
                                    width,
                                    destination,
                                    extra,
                                    u64::from_le_bytes(data),
                                    &r,
                                );
                                assert_arch(kind, &actual.state.registers, &expect);
                                assert_eq!(actual.status, RunStatus::Returned(expect[0]));
                            } else {
                                let RunStatus::Fault(f) = actual.status else {
                                    panic!()
                                };
                                assert_eq!(
                                    (f.address, f.width, f.access),
                                    (address, width.into(), AccessKind::Read)
                                );
                                assert_arch(Kind::Mulx, &actual.state.registers, &r);
                            }
                            assert_eq!(actual.state.memory, memory);
                        }
                    }
                }
            }
        }
    }
}

fn loads(expr: &nirvana::ir::Expr) -> usize {
    use nirvana::ir::Expr;
    match expr {
        Expr::Load { address, .. } => 1 + loads(address),
        Expr::CheckMemory { address, .. } | Expr::Unary(_, address) => loads(address),
        Expr::Binary(_, a, b) => loads(a) + loads(b),
        Expr::Select {
            condition,
            taken,
            not_taken,
        } => loads(condition) + loads(taken) + loads(not_taken),
        Expr::Const(_) | Expr::Register(_) => 0,
    }
}

#[test]
fn unchanged_flags_retain_their_availability_and_bzhi_parity_stays_undefined() {
    for kind in KINDS {
        for initialized in [false, true] {
            for condition in 0..16 {
                let mut bytes = if initialized {
                    vec![0x39, 0xc0]
                } else {
                    vec![]
                };
                let instruction = code(kind, Width::U64, 8, 9, 0, false);
                bytes.extend_from_slice(&instruction[..instruction.len() - 1]);
                bytes.extend([0x0f, 0x90 + condition, 0xc0, 0xc3]);
                let available = if kind == Kind::Bzhi {
                    condition != 10 && condition != 11
                } else {
                    initialized
                };
                let result = x86::lift(&bytes, 0, 0);
                assert_eq!(
                    result.is_ok(),
                    available,
                    "{kind:?} initialized={initialized} condition={condition}"
                );
                if !available {
                    assert!(matches!(result, Err(x86::LiftError::UndefinedFlags { .. })));
                }
            }
        }
    }
}
