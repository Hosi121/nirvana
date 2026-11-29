use super::*;

fn check_stack_aliases(compiler: Option<&str>, word: bool) {
    use crate::support::{checked_c, native};
    use nirvana::ir::{AccessKind, RunStatus};
    use std::fmt::Write as _;
    let scratch = native::Scratch::new();
    let object = scratch.0.join("population.o");
    let fixture = native::fixture_root().join(if word {
        "bitsets/population-word.c"
    } else {
        "bitsets/population.c"
    });
    if let Some(compiler) = compiler {
        native::compile(
            std::process::Command::new(compiler)
                .args([
                    "-std=c11",
                    "-O0",
                    "-mno-popcnt",
                    "-fno-stack-protector",
                    "-c",
                ])
                .arg(&fixture)
                .arg("-o")
                .arg(&object),
        );
    } else {
        native::compile_c(
            &fixture,
            &object,
            &["-O0", "-mpopcnt", "-fno-stack-protector", "-c"],
        );
    }
    let lifted = nirvana::frontend::lift_elf(&std::fs::read(object).unwrap(), "fixture").unwrap();
    let p = &lifted.program;
    let output = nirvana::readable::emit_readable_c_with_options(
        p,
        nirvana::readable::ReadableOptions {
            stack_register: Some(Reg(nirvana::x86::RSP)),
            recover_objects: true,
            coalesce_locals: true,
            compact_memory: true,
        },
    )
    .unwrap();
    let counts: Vec<_> = output
        .locals
        .iter()
        .filter(|local| local.role == Some(ValueRole::BitCount))
        .collect();
    assert_eq!(
        counts.len(),
        1,
        "the saved count purpose should remain visible"
    );
    assert!(counts[0].name.starts_with("bit_count"));
    assert_eq!(
        counts[0].width,
        Width::U64,
        "aliased reloads retain their full width"
    );
    assert!(output.code.contains(&counts[0].name));
    const BASE: u64 = 4096;
    const SIZE: usize = 1024;
    const STACK: u64 = BASE + 768;
    let mut input = String::new();
    let mut expected = Vec::new();
    let mut outside_count = 0;
    for address in (STACK - 128..STACK).chain([BASE - 1, BASE + SIZE as u64 - 4]) {
        for value in [0, 1, u64::MAX] {
            let words = [value, 17, 19, 23];
            writeln!(
                input,
                "{address} {} {} {} {}",
                words[0], words[1], words[2], words[3]
            )
            .unwrap();
            let mut memory: Vec<u8> = (0..SIZE)
                .map(|i| i.wrapping_mul(29).wrapping_add(7) as u8)
                .collect();
            for (word, value) in words.into_iter().enumerate() {
                if let Some(offset) = address
                    .checked_add(word as u64 * 8)
                    .and_then(|a| a.checked_sub(BASE))
                    .filter(|&o| o <= SIZE as u64 - 8)
                {
                    memory[offset as usize..offset as usize + 8]
                        .copy_from_slice(&value.to_le_bytes());
                }
            }
            let mut registers = vec![0; p.register_count()];
            registers[nirvana::x86::RDI] = address;
            registers[nirvana::x86::RSP] = STACK;
            let report = p.run_with_memory(&registers, BASE, &memory, 4096).unwrap();
            let mut row = match report.status {
                RunStatus::Returned(value) => {
                    outside_count += usize::from(value > 64);
                    vec![0, 0, 0, 0, value]
                }
                RunStatus::Fault(f) => vec![
                    1,
                    f.address,
                    if f.access == AccessKind::Read { 1 } else { 2 },
                    f.width.bytes() as u64,
                    0,
                ],
                other => panic!("{other:?}"),
            };
            row.extend(
                report
                    .state
                    .memory
                    .chunks_exact(8)
                    .map(|b| u64::from_le_bytes(b.try_into().unwrap())),
            );
            expected.push(row);
        }
    }
    assert!(
        outside_count > 0,
        "the aliased reload must exhibit a value beyond0..64"
    );
    let source = scratch.0.join("generated.c");
    std::fs::write(
        &source,
        checked_c::source_with_stack(&output, p.register_count(), 4, SIZE, STACK),
    )
    .unwrap();
    for opt in ["-O0", "-O2"] {
        let binary = scratch.0.join(opt);
        native::compile_c(
            &source,
            &binary,
            &[
                opt,
                "-fsanitize=undefined",
                "-fno-sanitize-recover=undefined",
            ],
        );
        assert_eq!(native::run_fields(&binary, &input, 5 + SIZE / 8), expected);
    }
    println!(
        "{outside_count} aliased machine returns exceed64; {} full-RAM/fault C comparisons; {} named count purposes",
        expected.len() * 2,
        output
            .locals
            .iter()
            .filter(|local| local.role == Some(ValueRole::BitCount))
            .count()
    );
}

#[test]
fn real_o0_stack_aliases_can_reload_values_outside_the_count_range() {
    check_stack_aliases(None, false);
}

#[test]
#[ignore = "requires Clang; set NIRVANA_CLANG"]
fn software_count_lifetimes_preserve_wide_aliased_reloads() {
    let compiler = std::env::var("NIRVANA_CLANG").unwrap_or_else(|_| "clang".into());
    check_stack_aliases(Some(&compiler), false);
    check_stack_aliases(Some(&compiler), true);
}
