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

fn check_wire(exe: &Path, input: &[u8], trace: &[u64], expected: &[u8], case: &str) {
    let bytes = run(exe, input);
    let mut out = bytes.as_slice();
    for (i, &pc) in trace.iter().enumerate() {
        let Some((word, rest)) = out.split_first_chunk::<8>() else {
            panic!(
                "{case} {} stopped before step {i} at {pc:#x}",
                exe.display()
            );
        };
        let actual = u64::from_le_bytes(*word);
        assert_eq!(
            actual,
            pc,
            "{case} {} step {i}: expected {pc:#x}, got {actual:#x}",
            exe.display()
        );
        out = rest;
    }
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
    let trace = &report.state.trace;
    let (status, budget) = match report.status {
        Status::Returned(_) => (0, STEPS),
        Status::UnknownTarget(pc) if pc == report.pc => (2, trace.len()),
        Status::Suspended(module_ir::Limit::Instructions) => (4, trace.len()),
        _ => panic!("{case}: {:?}", report.status),
    };
    assert_eq!(report.imports, freed.len());
    assert!(!trace.is_empty() && trace.len() <= budget);

    // One continuous run and another with the budget exhausted after
    // every instruction. Compare the latter's PC stream byte-for-byte;
    // the only extra inputs are two numbers, never the expected PCs.
    for single in [false, true] {
        let request = wire(&[budget as u64, u64::from(single)], input);
        let pcs = if single { trace.as_slice() } else { &[] };
        let mut expected = vec![
            status,
            report.pc,
            trace.len() as u64,
            if single {
                0
            } else {
                (budget - trace.len()) as u64
            },
            0,
            freed.len() as u64,
        ];
        expected.extend_from_slice(freed);
        expected.extend_from_slice(&report.state.registers);
        let all = wire(&expected, &report.state.memory);
        let label = format!("{case} single_step={single}");
        for exe in resume {
            check_wire(exe, &request, pcs, &all, &label);
        }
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
        check_wire(exe, input, &[], &result, case);
    }
}

#[path = "transfer/coverage.rs"]
mod coverage;
use coverage::Coverage;

#[path = "transfer/inflate.rs"]
mod inflate;
#[path = "transfer/inflate_fast.rs"]
mod inflate_fast;
#[path = "transfer/inflate_table.rs"]
mod inflate_table;
#[path = "transfer/yaml.rs"]
mod yaml;
#[path = "transfer/yaml_emit.rs"]
mod yaml_emit;
#[path = "transfer/yaml_reader.rs"]
mod yaml_reader;
#[path = "transfer/yaml_scan.rs"]
mod yaml_scan;
#[path = "transfer/zlib.rs"]
mod zlib;
