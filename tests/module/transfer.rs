//! Independent execution checks for the two newly measured source families.
//! See docs/evaluation.md for the hash-pinned build and observation contracts.
use crate::support::native;
use nirvana::{
    linked_elf::LinkedOptions,
    module_ir::{self, Limits, Module, RejectImports, Status},
};
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

fn inputs(project: &str) -> PathBuf {
    PathBuf::from(std::env::var_os("NIRVANA_TRANSFER_INPUTS").expect("set NIRVANA_TRANSFER_INPUTS"))
        .join(project)
}

fn check_hash(path: &Path, expect: &str) {
    let result = Command::new("sha256sum").arg(path).output().unwrap();
    assert!(result.status.success());
    assert_eq!(
        &result.stdout[..64],
        expect.as_bytes(),
        "{}",
        path.display()
    );
}

fn extract(archive: &Path, hash: &str, scratch: &Path) {
    check_hash(archive, hash);
    assert!(
        Command::new("tar")
            .arg("-xzf")
            .arg(archive)
            .arg("-C")
            .arg(scratch)
            .status()
            .unwrap()
            .success()
    );
}

fn run(exe: &Path, input: &[u8]) -> Vec<u8> {
    let out = native::run_output_bytes(exe, Some(input), Duration::from_secs(10));
    assert!(
        out.status.success(),
        "{} {:?} {}",
        exe.display(),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

fn wire(words: &[u64], ram: &[u8]) -> Vec<u8> {
    let mut data: Vec<_> = words.iter().flat_map(|v| v.to_le_bytes()).collect();
    data.extend_from_slice(ram);
    data
}

fn check_wire(exe: &Path, input: &[u8], expected: &[u8], case: &str) {
    let out = run(exe, input);
    assert_eq!(out.len(), expected.len(), "{case} {}", exe.display());
    if let Some(i) = out.iter().zip(expected).position(|(a, b)| a != b) {
        panic!(
            "{case} {} byte {i:#x}, expected {:#x}, observed {:#x}",
            exe.display(),
            expected[i],
            out[i]
        );
    }
}

fn compile(dir: &Path, stem: &str, definitions: &str, code: &str) -> [PathBuf; 2] {
    std::fs::write(dir.join(format!("{stem}.h")), code).unwrap();
    let template = native::fixture_root().join(format!("transfer/{stem}.c"));
    let source = dir.join(format!("{stem}.c"));
    std::fs::write(
        &source,
        format!(
            "{definitions}\n{}",
            std::fs::read_to_string(template).unwrap()
        ),
    )
    .unwrap();
    ["-O0", "-O2"].map(|opt| {
        let out = dir.join(format!("{stem}{opt}"));
        native::compile_c(
            &source,
            &out,
            &[opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"],
        );
        out
    })
}

const STEPS: usize = 1_000_000;

fn resumable(module: &Module, dir: &Path, record_free: bool) -> [PathBuf; 2] {
    let code = nirvana::module_readable::emit_c_with_locals(module)
        .unwrap()
        .code;
    let mut definitions =
        format!("#define NV_INSTRUCTION_LIMIT {STEPS}\n#define NV_IMPORT_LIMIT 0");
    if record_free {
        let pc = module
            .program
            .imports()
            .iter()
            .find(|i| i.name == "free")
            .unwrap()
            .address;
        definitions.push_str(&format!("\n#define FREE_PC UINT64_C({pc})"));
    }
    compile(dir, "resumable", &definitions, &code)
}

fn region(module: &Module, dir: &Path) -> [PathBuf; 2] {
    let c = nirvana::codegen::module_region::recover(module)
        .unwrap()
        .emit_result()
        .unwrap();
    let args = c
        .parameters
        .iter()
        .map(|r| format!("r[{}], ", r.0))
        .collect::<String>();
    let defs = format!(
        "#define RAM_BASE UINT64_C({})\n#define RAM_SIZE {}\n#define ARGS {args}",
        module.image.memory_base,
        module.image.memory.len()
    );
    compile(dir, "region", &defs, &c.code)
}

fn check_resumed(
    report: &module_ir::Report,
    resume: &[PathBuf; 2],
    freed: &[u64],
    input: &[u8],
    case: &str,
) {
    let Status::Returned(_) = report.status else {
        panic!("{case}: {:?}", report.status);
    };
    assert_eq!(report.imports, freed.len());
    let trace = &report.state.trace;
    let mut header = vec![
        0,
        report.pc,
        trace.len() as u64,
        (STEPS - trace.len()) as u64,
        0,
        freed.len() as u64,
    ];
    header.extend_from_slice(freed);
    header.extend_from_slice(&report.state.registers);
    let all = wire(&header, &report.state.memory);
    for exe in resume {
        check_wire(exe, input, &all, case);
    }
}

fn check_region(
    reader: &[PathBuf; 2],
    input: &[u8],
    case: &str,
    pc: u64,
    answer: Option<u64>,
    ram: &[u8],
) {
    // A returning region stops immediately before RET. It does not promise to expose
    // other registers or the guest instruction counter.
    let result = wire(&[pc, u64::from(answer.is_some()), answer.unwrap_or(0)], ram);
    for exe in reader {
        check_wire(exe, input, &result, case);
    }
}

fn reference(seed: u64, data: &[u8]) -> u64 {
    let (mut low, mut high) = (seed & 0xffff, seed >> 16);
    for &byte in data {
        low = (low + u64::from(byte)) % 65521;
        high = (high + low) % 65521;
    }
    (high << 16) | low
}

#[test]
#[ignore = "requires pinned zlib ELF and archive; see docs/evaluation.md"]
fn adler32_matches_original_and_bytewise_recurrence() {
    let work = native::Scratch::new();
    let dir = &work.0;
    let source = inputs("zlib");
    let elf = source.join("minigzip");
    check_hash(
        &elf,
        "ef23d13c0c56b36051098fe160dfcb3162afcde9c93798d616a2a73da45e0a1b",
    );
    extract(
        &source.join("zlib-1.3.1.tar.gz"),
        "9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23",
        dir,
    );
    let original = dir.join("original");
    native::compile(
        Command::new("gcc")
            .current_dir(dir.join("zlib-1.3.1"))
            .args(["-O2", "-g0", "-I.", "-DHAVE_UNISTD_H", "adler32.c"])
            .arg(native::fixture_root().join("transfer/adler32.c"))
            .arg("-o")
            .arg(&original),
    );
    let m = module_ir::lift_elf(
        &std::fs::read(elf).unwrap(),
        "adler32_z",
        LinkedOptions::default(),
    )
    .unwrap();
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

#[derive(Default)]
struct Releases(Vec<u64>);
impl module_ir::Environment for Releases {
    fn call(
        &mut self,
        name: &str,
        context: &mut module_ir::ExternalContext<'_>,
    ) -> Result<(), Status> {
        assert_eq!(name, "free");
        let address = context.registers()[7];
        assert_ne!(address, 0);
        assert!(!self.0.contains(&address));
        self.0.push(address);
        context.return_bits(0);
        Ok(())
    }
}

fn yaml_oracle(dir: &Path, source: &Path) -> PathBuf {
    extract(
        &source.join("yaml-0.2.5.tar.gz"),
        "c642ae9b75fee120b2d96c712538bd2cf283228d2337df2cf2988e3c02678ef4",
        dir,
    );
    let original = dir.join("original");
    native::compile(
        Command::new("gcc")
            .current_dir(dir.join("yaml-0.2.5"))
            .args([
                "-O2",
                "-g0",
                "-Iinclude",
                "-DYAML_VERSION_MAJOR=0",
                "-DYAML_VERSION_MINOR=2",
                "-DYAML_VERSION_PATCH=5",
                "-DYAML_VERSION_STRING=\"0.2.5\"",
                "src/api.c",
                "src/dumper.c",
                "src/emitter.c",
                "src/loader.c",
                "src/parser.c",
                "src/reader.c",
                "src/scanner.c",
                "src/writer.c",
            ])
            .arg(native::fixture_root().join("transfer/yaml-event.c"))
            .args(["-Wl,--wrap=free", "-o"])
            .arg(&original),
    );
    original
}

#[test]
#[ignore = "requires pinned LibYAML ELF and archive; see docs/evaluation.md"]
fn yaml_events_clear_the_object_and_release_owned_fields_in_order() {
    let dir = native::Scratch::new();
    let root = inputs("libyaml");
    let elf = root.join("run-parser");
    check_hash(
        &elf,
        "90e84f9c2aba901a1186bc4b67361ad4d11a8045a18e2f9eb78ba054a7e89635",
    );
    let original = yaml_oracle(&dir.0, &root);
    let m = module_ir::lift_elf(
        &std::fs::read(elf).unwrap(),
        "yaml_event_delete",
        LinkedOptions::default(),
    )
    .unwrap();
    let resume = resumable(&m, &dir.0, true);
    let projection = nirvana::codegen::module_region::recover(&m).unwrap();
    let reader = region(&m, &dir.0);
    let mut regs = m.initial_registers();
    regs[7] = regs[4] - 32768;
    let start = m.image.memory_offset(regs[7], 2048).unwrap();
    let mut visits = BTreeSet::new();
    let mut boundaries = BTreeSet::new();
    let (mut ran, mut total, mut releases) = (0, 0, 0);
    for kind in 1..=10 {
        let variants = match kind {
            3 => 8,         // version directive present/absent, zero to three tag directives
            6 | 7 | 9 => 4, // optional anchor and tag
            _ => 1,
        };
        for variant in 0..variants {
            let case = format!("type={kind} variant={variant}");
            let response = run(&original, &wire(&[regs[7], kind, variant], &[]));
            let word =
                |i: usize| u64::from_le_bytes(response[i * 8..i * 8 + 8].try_into().unwrap());
            let size = word(0) as usize;
            let count = word(1) as usize;
            assert!(count <= 8 && size <= 256);
            assert_eq!(response.len(), 80 + 2048 + size);
            let released = (2..2 + count).map(word).collect::<Vec<_>>();
            let (image, after) = response[80..].split_at(2048);
            assert!(after.iter().all(|x| *x == 0), "{case}");
            let mut ram = m.image.memory.clone();
            ram[start - 16..start].fill(0x5a);
            ram[start..start + 2048].copy_from_slice(image);
            let input = wire(&regs, &ram);
            let base = m.image.memory_base;
            let mut observed = Releases::default();
            let report = m
                .program
                .run(
                    &regs,
                    base,
                    &ram,
                    Limits {
                        instructions: STEPS,
                        imports: 8,
                    },
                    &mut observed,
                )
                .unwrap();
            assert_eq!(observed.0, released, "{case}");
            let bytes = &report.state.memory;
            assert_eq!(&bytes[start..start + size], after, "{case}");
            assert_eq!(&bytes[start - 16..start], &ram[start - 16..start], "{case}");
            assert_eq!(
                &bytes[start + size..start + 2048],
                &ram[start + size..start + 2048],
                "{case}"
            );
            check_resumed(&report, &resume, &released, &input, &case);

            // Compare the entry-only projection up to its first explicit
            // boundary. In particular, do not attribute a callee's effects
            // to a region which stops at the CALL instruction.
            let (n, &pc) = report
                .state
                .trace
                .iter()
                .enumerate()
                .find(|(_, pc)| projection.boundaries().contains_key(pc))
                .expect("region exit");
            let state = m
                .program
                .run(
                    &regs,
                    base,
                    &ram,
                    Limits {
                        instructions: n,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            assert_eq!(
                state.status,
                Status::Suspended(module_ir::Limit::Instructions),
                "{case}"
            );
            assert_eq!(state.pc, pc, "{case}");
            let answer =
                (projection.boundaries()[&pc] == "RET").then_some(state.state.registers[0]);
            check_region(&reader, &input, &case, pc, answer, &state.state.memory);
            visits.extend(report.state.trace.iter().copied());
            boundaries.insert((pc, projection.boundaries()[&pc]));
            ran += 1;
            total += report.state.trace.len();
            releases += count;
        }
    }
    assert_eq!(ran, 26);
    assert_eq!(releases, 51);
    eprintln!(
        "yaml_event_delete: {ran} events, {releases} releases, {total} steps, {} distinct PCs, boundaries {boundaries:#x?}",
        visits.len()
    );
}
