use crate::support::{checked_c, memory_checks, native};
use nirvana::ir::{AccessKind, RunStatus};
use std::fmt::Write as _;

fn memory(address: u64, input: &[u64; 4]) -> Vec<u8> {
    let mut memory: Vec<_> = (0..64).map(|i| (i * 29 + 7) as u8).collect();
    for (word, value) in input.iter().enumerate() {
        if let Some(location) = address.checked_add(word as u64 * 8)
            && (4096..=4152).contains(&location)
        {
            memory[(location - 4096) as usize..(location - 4096) as usize + 8]
                .copy_from_slice(&value.to_le_bytes());
        }
    }
    memory
}

#[test]
fn bundled_ranges_unused_checks_and_lazy_fault_order_match_portable_c() {
    let scratch = native::Scratch::new();
    let mut text = String::new();
    let mut inputs = Vec::new();
    for address in [
        0,
        1,
        4095,
        4096,
        4097,
        4104,
        4112,
        4128,
        4136,
        4144,
        4152,
        4160,
        u64::MAX,
    ] {
        for input in [[0; 4], [u64::MAX; 4], [7, 11, 19, 23]] {
            writeln!(
                text,
                "{address} {} {} {} {}",
                input[0], input[1], input[2], input[3]
            )
            .unwrap();
            inputs.push((address, input));
        }
    }
    for (name, program) in memory_checks::cases() {
        let mut expected = Vec::new();
        for (address, input) in &inputs {
            let mut registers = vec![0; 32];
            registers[7] = *address;
            registers[4] = 4160;
            let report = program
                .run_with_memory(&registers, 4096, &memory(*address, input), 4)
                .unwrap();
            let mut fields = match report.status {
                RunStatus::Returned(value) => vec![0, 0, 0, 0, value],
                RunStatus::Fault(f) => vec![
                    1,
                    f.address,
                    if f.access == AccessKind::Read { 1 } else { 2 },
                    f.width.bytes() as u64,
                    0,
                ],
                RunStatus::Suspended => panic!("unexpected suspension"),
            };
            fields.extend(
                report
                    .state
                    .memory
                    .chunks_exact(8)
                    .map(|b| u64::from_le_bytes(b.try_into().unwrap())),
            );
            expected.push(fields);
        }
        let core = nirvana::emit::emit_c(&program).unwrap();
        let mut versions = vec![(
            "core",
            checked_c::source_for_call(
                &core.code,
                "nirvana_fn(registers, memory, UINT64_C(4096), sizeof(memory))",
                32,
                4,
                64,
                4160,
            ),
        )];
        for coalesce in [false, true] {
            let output = nirvana::readable::emit_readable_c_with_options(
                &program,
                nirvana::readable::ReadableOptions {
                    coalesce_locals: coalesce,
                    ..Default::default()
                },
            )
            .unwrap();
            versions.push((
                if coalesce {
                    "readable-shared"
                } else {
                    "readable"
                },
                checked_c::source_with_size(&output, 32, 4, 64),
            ));
        }
        for (mode, source) in versions {
            let path = scratch.0.join(format!("{name}-{mode}.c"));
            std::fs::write(&path, source).unwrap();
            for opt in ["-O0", "-O2"] {
                let obj = scratch.0.join(format!("{name}-{mode}{opt}.o"));
                let bin = scratch.0.join(format!("{name}-{mode}{opt}"));
                native::object(&path, &obj, opt, "fixture");
                native::link(&[&obj], &bin);
                assert_eq!(
                    native::run_fields(&bin, &text, 13),
                    expected,
                    "{name}/{mode}/{opt}"
                );
            }
        }
    }
}
