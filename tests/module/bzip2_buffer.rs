//! Whole-buffer bzip2 decompression. Compare original library, lifted module
//! and unedited generated C. Guest malloc/free/memmove are explicit effects.
use crate::support::native;
use nirvana::{
    linked_elf::{LinkedOptions, Selection},
    module_ir::{self, Coverage, Environment, ExternalContext, Limits, Module, Status},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

const ENTRY: &str = "BZ2_bzBuffToBuffDecompress";
const LIMITS: Limits = Limits {
    instructions: 2_000_000,
    imports: 4096,
};

fn require_sha(path: &Path, expected: &str) {
    let dig = Command::new("sha256sum").arg(path).output().unwrap();
    assert!(dig.status.success());
    assert_eq!(&dig.stdout[..64], expected.as_bytes(), "{}", path.display());
}

fn original(elf: &Path, dir: &Path) -> PathBuf {
    require_sha(
        elf,
        "cf106e9c77e81ef294197a34a2a1c5df5e4212fa712b0bdad4358fd5bafd64f4",
    );
    let archive = elf.with_file_name("bzip2-1.0.8.tar.gz");
    require_sha(
        &archive,
        "ab5a03176ee106d3f0fa90e381da478ddae405918153cca248e682cd0c4a2269",
    );
    assert!(
        Command::new("tar")
            .arg("-xzf")
            .arg(archive)
            .arg("-C")
            .arg(dir)
            .status()
            .unwrap()
            .success()
    );
    let exe = dir.join("original");
    native::compile(
        Command::new("gcc")
            .current_dir(dir.join("bzip2-1.0.8"))
            .args([
                "-O2",
                "-g0",
                "-I.",
                "blocksort.c",
                "huffman.c",
                "crctable.c",
                "randtable.c",
                "compress.c",
                "decompress.c",
                "bzlib.c",
            ])
            .arg(native::fixture_root().join("bzip2-buffer/original.c"))
            .args(["-Wl,--wrap=malloc", "-Wl,--wrap=free", "-o"])
            .arg(&exe),
    );
    exe
}

struct Sample {
    name: String,
    input: Vec<u8>,
    expected: i32,
    plain: Option<Vec<u8>>,
}

fn samples(elf: &Path) -> Vec<Sample> {
    let pack = |plain: &[u8]| {
        let out = native::command_output(
            Command::new(elf)
                .env_remove("BZIP")
                .env_remove("BZIP2")
                .arg("-1c"),
            Some(plain),
            Duration::from_secs(5),
        );
        assert!(out.status.success());
        assert!(out.stdout.starts_with(b"BZh1") && out.stdout.len() < 1024);
        out.stdout
    };
    let plain = b"Nirvana C: alpha beta alpha alpha beta\0\xff\n";
    let valid = pack(plain);
    let mut rows = Vec::new();
    let mut push = |name: &str, packed: &[u8], args: [u32; 4], outcome: Result<&[u8], i32>| {
        assert!(packed.len() < 2048);
        let mut input: Vec<_> = args.into_iter().flat_map(u32::to_le_bytes).collect();
        input.extend_from_slice(packed);
        rows.push(Sample {
            name: format!("{name}/small={}", args[1]),
            input,
            expected: outcome.err().unwrap_or(0),
            plain: outcome.ok().map(<[u8]>::to_vec),
        });
    };
    let mut x = 0x17cd94a8_u32;
    let random: Vec<_> = (0..512)
        .map(|_| {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            (x >> 24) as u8
        })
        .collect();
    for (name, bytes) in [
        ("empty", vec![]),
        ("single", vec![0xff]),
        ("binary", plain.to_vec()),
        ("rle", b"aabbbccccdddddeeeeeefffgg".to_vec()),
        ("runs", vec![0; 765]),
        ("alphabet", (0..=255).collect()),
        ("pattern", b"1234\0".repeat(96)),
        ("lcg", random),
    ] {
        let packed = pack(&bytes);
        for small in 0..=1 {
            let n = bytes.len() as u32;
            push(name, &packed, [n, small, 0, 0], Ok(&bytes));
            if n > 0 {
                push(
                    &format!("{name}/short"),
                    &packed,
                    [n - 1, small, 0, 0],
                    Err(-8),
                );
            }
        }
    }
    for small in 0..=1 {
        let args = [1024, small, 0, 0];
        push("spare", &valid, args, Ok(plain));
        push(
            "suffix",
            &[valid.as_slice(), b"ignored"].concat(),
            args,
            Ok(plain),
        );
        push("concatenated", &valid.repeat(2), args, Ok(plain));
        for n in [0, 1, 3, 4, valid.len() / 2, valid.len() - 1] {
            push(&format!("truncated/{n}"), &valid[..n], args, Err(-7));
        }
        for (name, i, expected) in [
            ("magic", 0, -5),
            ("level", 3, -5),
            ("marker", 4, -4),
            ("block-crc", 10, -4),
            ("stream-crc", valid.len() - 2, -4),
        ] {
            let mut corrupt = valid.clone();
            corrupt[i] ^= 0x40;
            push(name, &corrupt, args, Err(expected));
        }
        for fail in 1..=2 + small {
            push(
                &format!("malloc/{fail}"),
                &valid,
                [1024, small, 0, fail],
                Err(-3),
            );
        }
    }
    push("invalid-mode", &valid, [1024, 2, 0, 0], Err(-2));
    push("invalid-verbosity", &valid, [1024, 0, 5, 0], Err(-2));
    rows
}

struct Heap {
    cursor: u64,
    end: u64,
    live: BTreeSet<u64>,
    fail_at: u32,
    calls: u32,
    releases: u32,
    moves: u32,
}

impl Environment for Heap {
    fn call(&mut self, name: &str, ctx: &mut ExternalContext<'_>) -> Result<(), Status> {
        let first = ctx.registers()[7];
        let value = match name {
            "malloc" => {
                self.calls += 1;
                if self.calls == self.fail_at {
                    0
                } else {
                    let addr = self.cursor;
                    assert!(first != 0 && first <= self.end - addr);
                    self.cursor = (addr + first).next_multiple_of(16);
                    assert!(self.live.insert(addr));
                    addr
                }
            }
            "free" => {
                assert!(self.live.remove(&first));
                self.releases += 1;
                0
            }
            "memmove" => {
                let bytes = ctx
                    .read(ctx.registers()[6], ctx.registers()[2] as usize)?
                    .to_vec();
                ctx.write(first, &bytes)?;
                self.moves += 1;
                first
            }
            _ => return Err(Status::UnsupportedImport(name.into())),
        };
        ctx.return_bits(value);
        Ok(())
    }
}

fn read32(bytes: &[u8], n: usize) -> u32 {
    u32::from_le_bytes(bytes[n * 4..n * 4 + 4].try_into().unwrap())
}

fn interpret(module: &Module, sample: &Sample) -> (module_ir::Report, Heap) {
    let input = &sample.input;
    let mut regs = module.initial_registers();
    let mut memory = module.image.memory.clone();
    assert!(module.program.memory_layout().is_none());
    let start = memory.len();
    let base = module.image.memory_base;
    let p = base + start as u64;
    memory.resize(start + (1 << 20), 0xa5);
    memory[start..start + 4].copy_from_slice(&input[..4]);
    let packed = &input[16..];
    memory[start + 2048..start + 2048 + packed.len()].copy_from_slice(packed);
    regs[7] = p + 136;
    regs[6] = p;
    regs[2] = p + 2048;
    regs[1] = packed.len() as u64;
    regs[8] = read32(input, 1).into();
    regs[9] = read32(input, 2).into();
    let mut heap = Heap {
        cursor: (p + 4096).next_multiple_of(16),
        end: base + memory.len() as u64,
        live: BTreeSet::new(),
        fail_at: read32(input, 3),
        calls: 0,
        releases: 0,
        moves: 0,
    };
    let result = module
        .program
        .run(&regs, base, &memory, LIMITS, &mut heap)
        .unwrap();
    (result, heap)
}

fn equal_bytes(expected: &[u8], observed: &[u8], name: &str) {
    assert_eq!(expected.len(), observed.len(), "{name}");
    if let Some(i) = expected.iter().zip(observed).position(|(a, b)| a != b) {
        panic!(
            "{name}: offset {i:#x} expected {:#x}, got {:#x}",
            expected[i], observed[i]
        );
    }
}

fn run(exe: &Path, sample: &Sample) -> Vec<u8> {
    let output = native::run_output_bytes(exe, Some(&sample.input), Duration::from_secs(10));
    assert!(
        output.status.success(),
        "{} {:?} {}: {}",
        exe.display(),
        output.status,
        sample.name,
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn compile(module: &Module, dir: &Path) -> [PathBuf; 2] {
    let pc = |name| {
        module
            .program
            .imports()
            .iter()
            .find(|i| i.name == name)
            .unwrap_or_else(|| panic!("missing import {name}"))
            .address
    };
    let mut harness = String::new();
    for name in ["malloc", "free", "memmove"] {
        harness.push_str(&format!(
            "#define {}_PC UINT64_C({:#x})\n",
            name.to_uppercase(),
            pc(name)
        ));
    }
    harness.push_str(&format!(
        "#define NV_INSTRUCTION_LIMIT UINT64_C({})\n",
        LIMITS.instructions
    ));
    harness.push_str(include_str!("../fixtures/bzip2-buffer/replay.c"));
    let path = dir.join("replay.c");
    std::fs::write(&path, harness).unwrap();
    let c = nirvana::module_readable::emit_c_with_locals(module).unwrap();
    std::fs::write(dir.join("generated.c"), c.code).unwrap();
    ["-O0", "-O2"].map(|opt| {
        let exe = dir.join(opt);
        native::compile_c(
            &path,
            &exe,
            &[opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"],
        );
        exe
    })
}

#[test]
#[ignore = "requires pinned bzip2 ELF and original archive; see docs/evaluation.md"]
fn whole_buffer_matches_original_including_partial_writes() {
    let path = PathBuf::from(std::env::var_os("NIRVANA_BZIP2_ELF").expect("set NIRVANA_BZIP2_ELF"));
    let scratch = native::Scratch::new();
    let original = original(&path, &scratch.0);
    let bytes = std::fs::read(&path).unwrap();
    let options = LinkedOptions::default();
    let cases = samples(&path);
    assert_eq!(cases.len(), 65);
    let baseline = module_ir::lift_elf(&bytes, ENTRY, options).unwrap();
    assert_eq!(
        interpret(&baseline, &cases[0]).0.status,
        Status::UnknownTarget(0x1cab0)
    );
    let module = module_ir::lift_selected(
        &bytes,
        Selection::Name(ENTRY),
        options,
        Coverage::FollowCallbacks,
    )
    .unwrap();
    for callback in ["default_bzalloc", "default_bzfree"] {
        assert!(
            module
                .program
                .functions()
                .iter()
                .any(|f| f.name == callback),
            "{callback}"
        );
    }
    let start = module.image.memory.len();
    let mut counts = BTreeMap::new();
    let mut expected = Vec::new();
    let mut sites = BTreeSet::new();
    let mut total = 0;
    for sample in &cases {
        let name = &sample.name;
        let actual = run(&original, sample);
        assert_eq!(
            read32(&actual, 0) as i32,
            sample.expected,
            "original {name}"
        );
        let capacity = read32(&sample.input, 0) as usize;
        let dst = &actual[16..];
        assert!(
            dst[..8]
                .iter()
                .chain(&dst[8 + capacity..])
                .all(|&b| b == 0xa5),
            "guard {name}"
        );
        if let Some(plain) = &sample.plain {
            assert_eq!(read32(&actual, 1) as usize, plain.len(), "{name}");
            equal_bytes(plain, &dst[8..8 + plain.len()], name);
        }
        let (report, heap) = interpret(&module, sample);
        let Status::Returned(value) = report.status else {
            panic!(
                "{name}: {:?} pc={:#x} steps={}",
                report.status,
                report.pc,
                report.state.trace.len()
            )
        };
        assert_eq!(value as u32, read32(&actual, 0), "return {name}");
        let ram = &report.state.memory[start..];
        assert_eq!(read32(ram, 0), read32(&actual, 1), "size {name}");
        equal_bytes(&actual[16..], &ram[128..128 + 1040], name);
        assert_eq!(
            [heap.calls, heap.releases],
            [read32(&actual, 2), read32(&actual, 3)],
            "allocations {name}"
        );
        assert!(heap.live.is_empty(), "{name}");
        assert_eq!(
            report.imports,
            (heap.calls + heap.releases + heap.moves) as usize
        );
        *counts.entry(sample.expected).or_insert(0) += 1;
        sites.extend(report.state.trace.iter().copied());
        let steps = report.state.trace.len();
        total += steps;
        let header = [
            0,
            report.pc,
            steps as u64,
            (LIMITS.instructions - steps) as u64,
            heap.calls.into(),
            heap.releases.into(),
            heap.moves.into(),
        ];
        let mut row: Vec<_> = header
            .into_iter()
            .chain(report.state.registers)
            .flat_map(u64::to_le_bytes)
            .collect();
        row.extend(report.state.memory);
        expected.push(row);
    }
    eprintln!(
        "original vs IR {:?}, {total} started, {} distinct PCs; {} -> {} lifted functions",
        counts,
        sites.len(),
        baseline.program.functions().len(),
        module.program.functions().len()
    );
    for exe in compile(&module, &scratch.0) {
        for (sample, row) in cases.iter().zip(&expected) {
            equal_bytes(
                row,
                &run(&exe, sample),
                &format!("{} {}", exe.display(), sample.name),
            );
        }
        eprintln!(
            "{:?}: {} exact register, PC, budget, heap and RAM comparisons",
            exe.file_name().unwrap(),
            cases.len()
        );
    }
}
