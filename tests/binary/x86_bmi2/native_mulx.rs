use super::*;

#[cfg(target_arch = "x86_64")]
fn native_mulx(width: Width, form: usize, input: [u64; 4], seed: u64) -> ([u64; 4], u64) {
    use std::arch::asm;
    let [mut ax, mut dx, mut high, mut low] = input;
    let flags: u64;
    macro_rules! instruction {
        ($op:literal) => { unsafe {
            asm!("push {seed}", "popfq", $op, "pushfq", "pop {flags}", "cld",
                seed=in(reg)seed, inout("rax")ax, inout("rdx")dx,
                inout("r8")high, inout("r9")low, flags=lateout(reg)flags);
        }};
    }
    match (width, form) {
        (Width::U32, 0) => instruction!("mulx r8d, r9d, eax"),
        (Width::U64, 0) => instruction!("mulx r8, r9, rax"),
        (Width::U32, 1) => instruction!("mulx r8d, r8d, eax"),
        (Width::U64, 1) => instruction!("mulx r8, r8, rax"),
        (Width::U32, 2) => instruction!("mulx edx, r9d, eax"),
        (Width::U64, 2) => instruction!("mulx rdx, r9, rax"),
        (Width::U32, 3) => instruction!("mulx r8d, edx, eax"),
        (Width::U64, 3) => instruction!("mulx r8, rdx, rax"),
        (Width::U32, 4) => instruction!("mulx r8d, r9d, r8d"),
        (Width::U64, 4) => instruction!("mulx r8, r9, r8"),
        (Width::U32, 5) => instruction!("mulx r8d, r9d, r9d"),
        (Width::U64, 5) => instruction!("mulx r8, r9, r9"),
        (Width::U32, 6) => instruction!("mulx r8d, r9d, edx"),
        (Width::U64, 6) => instruction!("mulx r8, r9, rdx"),
        (Width::U32, 7) => instruction!("mulx edx, edx, edx"),
        (Width::U64, 7) => instruction!("mulx rdx, rdx, rdx"),
        (Width::U32, 8) => instruction!("mulx eax, edx, eax"),
        (Width::U64, 8) => instruction!("mulx rax, rdx, rax"),
        (Width::U32, 9) => instruction!("mulx r8d, r9d, dword ptr [r8]"),
        (Width::U64, 9) => instruction!("mulx r8, r9, qword ptr [r8]"),
        (Width::U32, 10) => instruction!("mulx r8d, r9d, dword ptr [r9]"),
        (Width::U64, 10) => instruction!("mulx r8, r9, qword ptr [r9]"),
        (Width::U32, 11) => instruction!("mulx r8d, r9d, dword ptr [rdx]"),
        (Width::U64, 11) => instruction!("mulx r8, r9, qword ptr [rdx]"),
        _ => unreachable!(),
    }
    ([ax, dx, high, low], flags)
}

#[test]
#[cfg(target_arch = "x86_64")]
fn native_full_products_confirm_aliases_memory_inputs_and_unchanged_flags() {
    if !std::is_x86_feature_detected!("bmi2") {
        eprintln!("skip native BMI2");
        return;
    }
    let forms = [
        (8, 9, 0, false),
        (8, 8, 0, false),
        (2, 9, 0, false),
        (8, 2, 0, false),
        (8, 9, 8, false),
        (8, 9, 9, false),
        (8, 9, 2, false),
        (2, 2, 2, false),
        (0, 2, 0, false),
        (8, 9, 8, true),
        (8, 9, 9, true),
        (8, 9, 2, true),
    ];
    let mut cases = 0;
    for width in WIDTHS {
        for (form, &(high, low, source, memory)) in forms.iter().enumerate() {
            let p = x86::lift(&code(Kind::Mulx, width, high, low, source, memory), 0, 0).unwrap();
            for left in VALUES {
                for right in VALUES {
                    for pattern in [0, 31, 42] {
                        let mut bytes = [0u8; 24];
                        bytes[1..9].copy_from_slice(&right.to_le_bytes());
                        let data = &bytes[1..];
                        let address = data.as_ptr() as u64;
                        let mut r = input(pattern);
                        r[0] = right;
                        r[2] = left;
                        r[8] = left ^ 0x1234_5678_aaaa_bbbb;
                        r[9] = right.rotate_left(17);
                        if memory {
                            r[source as usize] = address;
                        }
                        let value = if memory {
                            right & width.mask()
                        } else {
                            r[source as usize]
                        };
                        let expect = expected(Kind::Mulx, width, high, low, value, &r);
                        let seed = FLAGS
                            .iter()
                            .fold(0x202, |flags, (reg, bit)| flags | (r[*reg] << bit));
                        let (actual, flags) =
                            native_mulx(width, form, [r[0], r[2], r[8], r[9]], seed);
                        assert_eq!(
                            actual,
                            [expect[0], expect[2], expect[8], expect[9]],
                            "{width:?} form{form} {left:x} {right:x}"
                        );
                        for (reg, bit) in FLAGS {
                            assert_eq!((flags >> bit) & 1, expect[reg], "form{form} flag{reg}");
                        }
                        let report = if memory {
                            p.run_with_memory(&r, address, data, 2)
                        } else {
                            p.run_with_memory(&r, 0, &[], 2)
                        }
                        .unwrap();
                        assert_arch(Kind::Mulx, &report.state.registers, &expect);
                        assert_eq!(report.status, RunStatus::Returned(expect[0]));
                        cases += 1;
                    }
                }
            }
        }
    }
    println!("{cases} native BMI2 MULX register/memory/alias/flag comparisons");
}
