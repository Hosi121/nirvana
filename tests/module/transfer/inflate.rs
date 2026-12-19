//! Follow a full inflate(Z_FINISH) from an initialized z_stream through the
//! state checks, block dispatcher, table builders, decoding and trailer.
use super::zlib::{zlib_module, zlib_oracle};
use super::*;

const BRANCH: u64 = 0x1b634;
const TABLE: u64 = 0x243c0;
const STATE: usize = 112;

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

fn run_to(m: &Module, regs: &[u64], ram: &[u8], instructions: usize) -> module_ir::Report {
    m.program
        .run(
            regs,
            m.image.memory_base,
            ram,
            Limits {
                instructions,
                imports: 0,
            },
            &mut RejectImports,
        )
        .unwrap()
}

fn samples() -> Vec<(u64, u64, Vec<u8>, u64)> {
    let mut out = vec![];
    for wrapper in 0..=2 {
        for (plain, avail) in [
            (Vec::new(), 1024),
            (b"a".to_vec(), 2),
            ("圧縮した文字列".as_bytes().repeat(3), 128),
            (b"abac".repeat(64), 257),
            (b"abac".repeat(64), 258),
            (b"abac".repeat(200), 1024),
        ] {
            out.push((wrapper, 1, plain, avail));
        }
        out.push((wrapper, 2, b"abcdddde".repeat(120), 1024));
        if wrapper != 0 {
            out.push((wrapper, 3, b"bad checksum".repeat(12), 1024));
        }
    }
    out.push((2, 4, b"bad size".repeat(8), 1024));
    // No bytes, a partial block header, empty fixed or stored blocks,
    // reserved block types, invalid stored length, malformed coding tables.
    for data in [
        vec![],
        vec![3],
        vec![3, 0],
        vec![1, 0, 0, 255, 255],
        vec![7],
        vec![1, 0, 0, 0, 0],
        vec![5, 255, 255],
        vec![5, 0, 0, 0, 0],
    ] {
        out.push((0, 0, data, 1024));
    }
    out.extend([
        (1, 0, vec![0, 0], 1024),
        (1, 0, vec![0x78, 0x9c], 1024),
        (2, 0, vec![0x1f, 0x8b, 0, 0], 1024),
    ]);
    out
}

fn check_frame(m: &Module, ram: &[u8], base: usize, after: &[u8], record: &[u8], case: &str) {
    let mut actual = ram[base..base + after.len()].to_vec();
    let mut msg = &record[16..];
    if word(record, 8) != 0 {
        for (addr, len) in [(0x244c0, 512 * 4), (0x24440, 32 * 4)] {
            let off = m.image.memory_offset(addr, len).unwrap();
            assert_eq!(&ram[off..off + len], &msg[..len], "{case}");
            msg = &msg[len..];
        }
    }
    let pointer = word(&actual, 48);
    if pointer != 0 {
        assert_eq!(msg.last(), Some(&0), "{case}");
        let off = m.image.memory_offset(pointer, msg.len()).unwrap();
        assert_eq!(&ram[off..off + msg.len()], msg, "{case}");
        actual[48..56].fill(0);
    } else {
        assert!(msg.is_empty(), "{case}");
    }
    if let Some(at) = actual.iter().zip(after).position(|(a, b)| a != b) {
        panic!(
            "{case}: native byte {at:#x} = {}, observed {}",
            after[at], actual[at]
        );
    }
}

#[test]
#[ignore = "requires pinned zlib ELF and archive; see docs/evaluation.md"]
fn complete_raw_zlib_and_gzip_streams() {
    let dir = native::Scratch::new();
    let m = zlib_module("inflate");
    let original = zlib_oracle(
        &dir.0,
        &[
            "inflate.c",
            "inftrees.c",
            "inffast.c",
            "deflate.c",
            "trees.c",
            "adler32.c",
            "crc32.c",
            "zutil.c",
        ],
        "inflate.c",
    );
    let mut oracle = Vec::new();
    let mut coverage = Coverage::default();
    let mut results = [0; 3];
    let mut dispatches = BTreeSet::new();
    let mut template = None;
    for (index, (wrapper, kind, bytes, avail)) in samples().into_iter().enumerate() {
        let mut regs = m.initial_registers();
        regs[7] = ((regs[4] - 32768) & !15) + (index as u64 % 2) * 8;
        regs[6] = 4; // Z_FINISH
        for save in [3, 5, 12, 13, 14, 15] {
            regs[save] = 0xdab0_dab1_a0b1_0000 ^ ((save as u64) << 8) ^ index as u64;
        }
        let case = format!(
            "inflate {index} wrapper={wrapper} kind={kind} size={} avail={avail}",
            bytes.len()
        );
        let reference = run(
            &original,
            &wire(&[regs[7], wrapper, kind, bytes.len() as u64, avail], &bytes),
        );
        let size = word(&reference, 0) as usize;
        let (before, tail) = reference[8..].split_at(size);
        let (after, record) = tail.split_at(size);
        let mut ram = m.image.memory.clone();
        let base = m.image.memory_offset(regs[7], size).unwrap();
        ram[base..base + size].copy_from_slice(before);
        if index == 0 {
            template = Some((regs.clone(), ram.clone(), base));
        }
        let report = run_to(&m, &regs, &ram, STEPS);
        let Status::Returned(answer) = report.status else {
            panic!(
                "{case}: {:?} at {:#x}, last steps {:x?}",
                report.status,
                report.pc,
                &report.state.trace[report.state.trace.len().saturating_sub(15)..]
            );
        };
        assert_eq!(answer as u32, word(record, 0) as u32, "{case}");
        results[match answer as i32 {
            1 => 0,
            -3 => 1,
            -5 => 2,
            x => panic!("{case}: {x}"),
        }] += 1;
        for save in [3, 5, 12, 13, 14, 15] {
            assert_eq!(report.state.registers[save], regs[save], "{case}");
        }
        check_frame(&m, &report.state.memory, base, after, record, &case);
        for window in report.state.trace.windows(2) {
            if window[0] == BRANCH {
                dispatches.insert(window[1]);
            }
        }
        coverage.record(&report);
        oracle.push((report, wire(&regs, &ram), case));
    }
    eprintln!(
        "inflate: {} native, {results:?} end/data error/buffer error, {} targets, reached fast={} table={}",
        oracle.len(),
        dispatches.len(),
        coverage.visited.contains(&0x1aaa0),
        coverage.visited.contains(&0x1dcf0)
    );
    assert_eq!(results, [23, 8, 4]);
    coverage.check(&m, 1090, 52);
    assert!(coverage.visited.contains(&0x1aaa0));
    assert!(coverage.visited.contains(&0x1dcf0));
    let resume = resumable(&m, &dir.0, false);
    for (report, input, case) in oracle {
        check_resumed(&report, &resume, &[], &input, &case);
    }
    let (regs, ram, base) = template.unwrap();
    exercise_dispatch(&m, &regs, &ram, base, &resume);
}

// Start with an initialized stream but vary the mode independently. These
// are machine-state controls, never passed to the source library. Check
// both paths into each handler, including the four with shared reloads.
fn exercise_dispatch(
    m: &Module,
    regs: &[u64],
    template: &[u8],
    base: usize,
    resume: &[PathBuf; 2],
) {
    let table = m.image.memory_offset(TABLE, 31 * 4).unwrap();
    let entry = |key: usize| {
        let off = table + 4 * key;
        let delta = i32::from_le_bytes(template[off..off + 4].try_into().unwrap());
        TABLE.checked_add_signed(i64::from(delta)).unwrap()
    };
    let mut covered = BTreeSet::new();
    let mut checked = 0;
    for key in 0..31 {
        let mut ram = template.to_vec();
        let mode = 0x3f34 + key as u32;
        ram[base + STATE + 8..base + STATE + 12].copy_from_slice(&mode.to_le_bytes());
        // TYPE is advanced to TYPEDO at entry. Test the otherwise skipped
        // destination by changing only the live slot at index 12.
        if key == 11 {
            ram.copy_within(table + 44..table + 48, table + 48);
        }
        let dest = entry(key);
        let probe = run_to(m, regs, &ram, 128);
        let pos = probe
            .state
            .trace
            .iter()
            .position(|&pc| pc == BRANCH)
            .unwrap();
        assert_eq!(probe.state.trace[pos + 1], dest, "mode {key}");
        covered.insert(dest);
        let input = wire(regs, &ram);
        let budgets: &[usize] = if matches!(dest, 0x1bc70 | 0x1b988 | 0x1bb30 | 0x1c210) {
            &[0, 1, 2, 4, 8, 12]
        } else {
            &[1]
        };
        for &extra in budgets {
            let case = format!("inflate slot {key} dest={dest:#x} steps={extra}");
            let report = run_to(m, regs, &ram, pos + 1 + extra);
            assert_eq!(
                report.status,
                Status::Suspended(module_ir::Limit::Instructions),
                "{case}"
            );
            check_resumed(&report, resume, &[], &input, &case);
            checked += 1;
        }
    }
    assert_eq!(covered.len(), 31);
    assert_eq!(checked, 51);
    let mut changed = template.to_vec();
    changed[table..table + 4].copy_from_slice(&(-0x1234_i32).to_le_bytes());
    let report = run_to(m, regs, &changed, 128);
    assert_eq!(report.status, Status::UnknownTarget(TABLE - 0x1234));
    check_resumed(
        &report,
        resume,
        &[],
        &wire(regs, &changed),
        "changed inflate table",
    );
}
