use super::*;

#[cfg(target_arch = "x86_64")]
fn native(
    kind: Kind,
    width: Width,
    form: usize,
    initial: u64,
    source: u64,
    index: u64,
    seed: u64,
) -> (u64, u64) {
    use std::arch::asm;
    let mut value = initial;
    let flags: u64;
    macro_rules! instruction {($op:expr)=>{unsafe{asm!("push {seed}","popfq",$op,"pushfq","pop {flags}","cld",seed=in(reg)seed,value=inout(reg)value,source=in(reg)source,index=in(reg)index,flags=lateout(reg)flags);}};}
    macro_rules! dispatch {
        ($op:literal) => {
            match (width, form) {
                (Width::U32, 0) => instruction!(concat!($op, " {value:e}, {source:e}, {index:e}")),
                (Width::U64, 0) => instruction!(concat!($op, " {value}, {source}, {index}")),
                (Width::U32, 1) => instruction!(concat!(
                    $op,
                    " {value:e}, {value:e}, {index:e} /* {source} */"
                )),
                (Width::U64, 1) => {
                    instruction!(concat!($op, " {value}, {value}, {index} /* {source} */"))
                }
                (Width::U32, 2) => instruction!(concat!(
                    $op,
                    " {value:e}, {source:e}, {value:e} /* {index} */"
                )),
                (Width::U64, 2) => {
                    instruction!(concat!($op, " {value}, {source}, {value} /* {index} */"))
                }
                (Width::U32, 3) => instruction!(concat!(
                    $op,
                    " {value:e}, {source:e}, {source:e} /* {index} */"
                )),
                (Width::U64, 3) => {
                    instruction!(concat!($op, " {value}, {source}, {source} /* {index} */"))
                }
                (Width::U32, 4) => instruction!(concat!(
                    $op,
                    " {value:e}, {value:e}, {value:e} /* {source} {index} */"
                )),
                (Width::U64, 4) => instruction!(concat!(
                    $op,
                    " {value}, {value}, {value} /* {source} {index} */"
                )),
                (Width::U32, 5) => {
                    instruction!(concat!($op, " {value:e}, dword ptr [{source}], {index:e}"))
                }
                (Width::U64, 5) => {
                    instruction!(concat!($op, " {value}, qword ptr [{source}], {index}"))
                }
                (Width::U32, 6) => instruction!(concat!(
                    $op,
                    " {value:e}, dword ptr [{value}], {index:e} /* {source} */"
                )),
                (Width::U64, 6) => instruction!(concat!(
                    $op,
                    " {value}, qword ptr [{value}], {index} /* {source} */"
                )),
                (Width::U32, 7) => instruction!(concat!(
                    $op,
                    " {value:e}, dword ptr [{index}], {index:e} /* {source} */"
                )),
                (Width::U64, 7) => instruction!(concat!(
                    $op,
                    " {value}, qword ptr [{index}], {index} /* {source} */"
                )),
                _ => unreachable!(),
            }
        };
    }
    match kind {
        Kind::Shlx => dispatch!("shlx"),
        Kind::Shrx => dispatch!("shrx"),
        Kind::Sarx => dispatch!("sarx"),
        Kind::Bzhi => dispatch!("bzhi"),
        Kind::Mulx => unreachable!(),
    }
    (value, flags)
}

#[test]
#[cfg(target_arch = "x86_64")]
fn native_shifts_and_masks_confirm_counts_aliases_memory_widths_and_defined_flags() {
    if !std::is_x86_feature_detected!("bmi2") {
        eprintln!("skip native BMI2");
        return;
    }
    let mut cases = 0;
    for kind in [Kind::Shlx, Kind::Shrx, Kind::Sarx, Kind::Bzhi] {
        for width in WIDTHS {
            for form in 0..8 {
                let (source, extra, memory) = match form {
                    0 => (9, 1, false),
                    1 => (8, 1, false),
                    2 => (9, 8, false),
                    3 => (9, 9, false),
                    4 => (8, 8, false),
                    5 => (9, 1, true),
                    6 => (8, 1, true),
                    7 => (1, 1, true),
                    _ => unreachable!(),
                };
                let p = x86::lift(&code(kind, width, 8, extra, source, memory), 0, 0).unwrap();
                for value in VALUES {
                    for count in [0, 1, 31, 32, 63, 64, 65, 255, 256, u64::MAX] {
                        for pattern in [0, 31, 42] {
                            let mut bytes = [0; 24];
                            bytes[1..9].copy_from_slice(&value.to_le_bytes());
                            let data = &bytes[1..];
                            let address = data.as_ptr() as u64;
                            let initial = value.rotate_left(11) ^ 0xfedc_ba98_7654_3210;
                            let mut r = input(pattern);
                            r[8] = initial;
                            r[9] = value;
                            r[1] = count;
                            if memory {
                                r[source as usize] = address;
                            }
                            let expect = expected(
                                kind,
                                width,
                                8,
                                extra,
                                if memory {
                                    value & width.mask()
                                } else {
                                    r[source as usize]
                                },
                                &r,
                            );
                            let seed = FLAGS
                                .iter()
                                .fold(0x202, |f, (reg, bit)| f | (r[*reg] << bit));
                            let native_initial = if form == 6 { address } else { initial };
                            let native_source = if memory { address } else { value };
                            let native_index = if form == 7 { address } else { count };
                            let (actual, flags) = native(
                                kind,
                                width,
                                form,
                                native_initial,
                                native_source,
                                native_index,
                                seed,
                            );
                            assert_eq!(
                                actual, expect[8],
                                "{kind:?} {width:?} form{form} value{value:x} count{count:x}"
                            );
                            for (reg, bit) in FLAGS {
                                if kind != Kind::Bzhi || reg != x86::PF {
                                    assert_eq!(
                                        (flags >> bit) & 1,
                                        expect[reg],
                                        "{kind:?} {width:?} form{form} flag{reg}"
                                    );
                                }
                            }
                            let report = if memory {
                                p.run_with_memory(&r, address, data, 2)
                            } else {
                                p.run_with_memory(&r, 0, &[], 2)
                            }
                            .unwrap();
                            assert_arch(kind, &report.state.registers, &expect);
                            assert_eq!(report.status, RunStatus::Returned(expect[0]));
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    println!("{cases} native BMI2 shift/mask register/memory/alias/flag comparisons");
}
