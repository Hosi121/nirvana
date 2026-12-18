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

#[path = "transfer/coverage.rs"]
mod coverage;
use coverage::Coverage;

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
