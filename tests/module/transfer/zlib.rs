use super::*;

fn reference(seed: u64, data: &[u8]) -> u64 {
    let (mut low, mut high) = (seed & 0xffff, seed >> 16);
    for &byte in data {
        low = (low + u64::from(byte)) % 65521;
        high = (high + low) % 65521;
    }
    (high << 16) | low
}

pub(super) fn zlib_module(symbol: &str) -> Module {
    let elf = inputs("zlib").join("minigzip");
    check_hash(
        &elf,
        "ef23d13c0c56b36051098fe160dfcb3162afcde9c93798d616a2a73da45e0a1b",
    );
    module_ir::lift_elf(
        &std::fs::read(elf).unwrap(),
        symbol,
        LinkedOptions::default(),
    )
    .unwrap()
}

pub(super) fn zlib_oracle(dir: &Path, sources: &[&str], harness: &str) -> PathBuf {
    extract(
        &inputs("zlib").join("zlib-1.3.1.tar.gz"),
        "9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23",
        dir,
    );
    let original = dir.join("original");
    native::compile(
        Command::new("gcc")
            .current_dir(dir.join("zlib-1.3.1"))
            .args(["-O2", "-g0", "-I.", "-DHAVE_UNISTD_H"])
            .args(sources)
            .arg(native::fixture_root().join("transfer").join(harness))
            .arg("-o")
            .arg(&original),
    );
    original
}

#[test]
#[ignore = "requires pinned zlib ELF and archive; see docs/evaluation.md"]
fn adler32_matches_original_and_bytewise_recurrence() {
    let work = native::Scratch::new();
    let dir = &work.0;
    let original = zlib_oracle(dir, &["adler32.c"], "adler32.c");
    let m = zlib_module("adler32_z");
    let resume = resumable(&m, dir, false);
    let reader = region(&m, dir);
    let limits = Limits {
        instructions: STEPS,
        imports: 0,
    };
    let mut ran = 0;
    let mut sites = BTreeSet::new();
    let mut exits = BTreeSet::new();
    let mut total = 0usize;
    let mut sample = |seed: u64, data: &[u8], null: bool| {
        let n = data.len();
        let expected = if null { 1 } else { reference(seed, data) };
        let name = format!("seed={seed:#x} n={n} null={null}");
        let oracle = wire(&[seed, n as u64, u64::from(null)], data);
        assert_eq!(run(&original, &oracle), expected.to_le_bytes(), "{name}");
        let mut regs = m.initial_registers();
        for save in [3, 5, 12, 13, 14, 15] {
            regs[save] = 0xabcdef1200000000 + save as u64;
        }
        regs[7] = seed;
        regs[6] = if null {
            0
        } else {
            regs[4] - 32768 + (ran % 16) as u64
        };
        regs[2] = n as u64;
        let mut ram = m.image.memory.clone();
        if !null {
            let start = m.image.memory_offset(regs[6] - 16, n + 32).unwrap();
            ram[start..start + n + 32].fill(0xa5);
            ram[start + 16..start + n + 16].copy_from_slice(data);
        }
        let report = m
            .program
            .run(&regs, m.image.memory_base, &ram, limits, &mut RejectImports)
            .unwrap();
        assert_eq!(report.status, Status::Returned(expected), "{name}");
        for save in [3, 5, 12, 13, 14, 15] {
            assert_eq!(report.state.registers[save], regs[save], "{name}");
        }
        // Only the stack can change in the reference operation.
        let stack = m.image.memory_offset(regs[4] - 128, 136).unwrap();
        assert!(ram[..stack] == report.state.memory[..stack], "{name}");
        assert!(
            ram[stack + 128..] == report.state.memory[stack + 128..],
            "{name}"
        );
        let input = wire(&regs, &ram);
        check_resumed(&report, &resume, &[], &input, &name);
        check_region(
            &reader,
            &input,
            &name,
            *report.state.trace.last().unwrap(),
            Some(expected),
            &report.state.memory,
        );
        sites.extend(report.state.trace.iter().copied());
        exits.insert(*report.state.trace.last().unwrap());
        total += report.state.trace.len();
        ran += 1;
    };
    sample(0, &[], true);
    let mut state = 0x4792abcd_u32;
    let random: Vec<u8> = (0..11105)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state as u8
        })
        .collect();
    let lengths = [
        0, 1, 2, 7, 15, 16, 17, 31, 32, 33, 255, 256, 5551, 5552, 5553, 5568, 11104, 11105,
    ];
    for n in lengths {
        sample(1, &random[..n], false);
        sample(0xfff0fff0, &vec![255; n], false);
        sample(0x80008000, &vec![0; n], false);
        sample(
            reference(1, b"prefix"),
            &(0..n).map(|i| i as u8).collect::<Vec<_>>(),
            false,
        );
    }
    assert_eq!(ran, 73);
    let decoded: BTreeSet<_> = m
        .program
        .instructions()
        .iter()
        .map(|i| i.address())
        .collect();
    assert_eq!(sites, decoded, "every lifted instruction should be visited");
    assert_eq!(exits.len(), 4);
    eprintln!(
        "adler32_z: {ran} inputs, {total} steps, {} distinct PCs, RETs {exits:#x?}",
        sites.len()
    );
}

#[test]
#[ignore = "requires pinned zlib ELF; see docs/evaluation.md"]
fn inflate_preserves_the_stack_and_table_pair_before_checking_stream_state() {
    let dir = native::Scratch::new();
    let m = zlib_module("inflate");
    let projection = nirvana::codegen::module_region::recover(&m).unwrap();
    const CALL: u64 = 0x1b5a9;
    assert_eq!(projection.boundaries().len(), 1);
    assert_eq!(projection.boundaries()[&CALL], "CALL");
    let reader = region(&m, &dir.0);
    let guard = m.image.thread_local.as_ref().unwrap().base + nirvana::x86::FS_GUARD_OFFSET;
    let guard = m.image.memory_offset(guard, 8).unwrap();
    let initial = m.initial_registers();
    for shift in [0, 16, 256, 4096] {
        for seed in [0, 1, 0xffffffff, 0xbacd_9876_5432_1245_u64] {
            let mut regs = initial.clone();
            regs[4] -= shift;
            for r in [3, 5, 6, 7, 12, 13, 14, 15, 32, 33, 34, 35] {
                regs[r] = seed.rotate_left(r as u32) ^ (r as u64);
            }
            let mut ram = m.image.memory.clone();
            ram[guard..guard + 8].copy_from_slice(&seed.to_le_bytes());
            let sp = regs[4] - 6 * 8 - 0x68;
            let offset = m.image.memory_offset(sp, 6 * 8 + 0x68).unwrap();
            ram[offset..offset + 152].fill(0xcc);
            let input = wire(&regs, &ram);
            let name = format!("seed={seed:#x} shift={shift}");
            let report = m
                .program
                .run(
                    &regs,
                    m.image.memory_base,
                    &ram,
                    Limits {
                        instructions: 18,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            assert_eq!(
                report.status,
                Status::Suspended(module_ir::Limit::Instructions)
            );
            assert_eq!(report.pc, CALL);
            // Independent offsets from this ELF. The two RIP-relative table
            // addresses are packed low/high and stored by a single MOVAPS.
            let frame = &mut ram[offset..offset + 152];
            for (i, r) in [3, 5, 12, 13, 14, 15].into_iter().enumerate() {
                frame[104 + i * 8..112 + i * 8].copy_from_slice(&regs[r].to_le_bytes());
            }
            frame[..8].copy_from_slice(&regs[7].to_le_bytes());
            frame[24..28].copy_from_slice(&(regs[6] as u32).to_le_bytes());
            frame[32..40].copy_from_slice(&0x244c0_u64.to_le_bytes());
            frame[40..48].copy_from_slice(&0x24440_u64.to_le_bytes());
            frame[88..96].copy_from_slice(&seed.to_le_bytes());
            assert!(report.state.memory == ram, "{name}");
            check_region(&reader, &input, &name, CALL, None, &ram);
        }
    }
}
