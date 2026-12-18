//! Large symbol catalogs retain required calls and explicit dynamic frontiers.
use crate::support::{module_fixture, native};
use module_fixture::{Case, check_generated, expected};
use nirvana::linked_elf::{self, LinkedOptions, Selection};
use nirvana::module_ir::{self, Coverage, Status};
use std::fmt::Write as _;

fn build(scratch: &native::Scratch, count: usize, filler: &str, late: &str) -> Vec<u8> {
    build_linked(scratch, count, filler, late, false)
}

fn build_linked(
    scratch: &native::Scratch,
    count: usize,
    filler: &str,
    late: &str,
    pie: bool,
) -> Vec<u8> {
    let mut source = String::from(
        ".text\n.globl fixture\n.type fixture,@function\nfixture:\n\
         mov (%rdi),%rax\ntest %rax,%rax\njnz indirect\ncall late\njmp finish\n\
         indirect:\ncall *8(%rdi)\nfinish:\nadd $1,%rax\nmov %rax,16(%rdi)\nret\n\
         .size fixture,.-fixture\n",
    );
    for index in 0..count {
        writeln!(source, ".globl noise_{index}\n.type noise_{index},@function\nnoise_{index}:\n{filler}\n.size noise_{index},.-noise_{index}").unwrap();
    }
    writeln!(source, ".globl late\n.type late,@function\nlate:\n{late}\n.size late,.-late\n.section .note.GNU-stack,\"\",@progbits").unwrap();
    let assembly = scratch.0.join("catalog.S");
    let binary = scratch.0.join("original");
    std::fs::write(&assembly, source).unwrap();
    module_fixture::build("cc", &assembly, &binary, "-O2", pie);
    std::fs::read(binary).unwrap()
}

#[test]
fn large_catalog_preserves_late_required_calls_and_open_dynamic_targets() {
    check_selected_closure(600, "ret");
}

#[test]
fn large_code_volume_selects_required_calls_with_a_small_symbol_catalog() {
    check_selected_closure(100, ".rept 400\nnop\n.endr\nret");
}

fn check_selected_closure(count: usize, filler: &str) {
    let scratch = native::Scratch::new();
    let bytes = build(&scratch, count, filler, "mov $41,%eax\nret");
    let last = format!("noise_{}", count - 1);
    let options = LinkedOptions {
        load_bias: 0,
        ..Default::default()
    };
    let module = module_ir::lift_elf(&bytes, "fixture", options).unwrap();
    assert_eq!(module.program.functions().len(), 2);
    assert!(module.program.functions().iter().any(|f| f.name == "late"));
    assert!(
        module
            .rejected_functions
            .iter()
            .any(|(name, reason)| name == &last
                && reason.contains("deferred outside selected direct call closure"))
    );
    let late = linked_elf::load(&bytes, "late", options)
        .unwrap()
        .image
        .function
        .address;
    let unavailable = linked_elf::load(&bytes, &last, options)
        .unwrap()
        .image
        .function
        .address;
    let mut cases = Vec::new();
    let mut rows = Vec::new();
    for input in [[0, 0, 17, 19], [1, late, 17, 19]] {
        let text = format!("{} {} {} {}\n", input[0], input[1], input[2], input[3]);
        let native = native::run_output(
            &scratch.0.join("original"),
            Some(&text),
            std::time::Duration::from_secs(5),
        );
        assert!(native.status.success());
        let output: Vec<u64> = String::from_utf8(native.stdout)
            .unwrap()
            .split_whitespace()
            .map(|n| n.parse().unwrap())
            .collect();
        assert_eq!(output, vec![42, input[0], input[1], 42, 19]);
        for budget in [0, 1, 2, 3, 4, 5, 8, 32] {
            let case = Case {
                input,
                pc: module.program.entry(),
                budget,
                patch: None,
            };
            let (row, status) = expected(&module, &case);
            if budget == 32 {
                assert_eq!(status, Status::Returned(42));
            }
            cases.push(case);
            rows.push(row);
        }
    }
    let unknown = Case {
        input: [1, unavailable, 17, 19],
        pc: module.program.entry(),
        budget: 32,
        patch: None,
    };
    let (row, status) = expected(&module, &unknown);
    assert_eq!(status, Status::UnknownTarget(unavailable));
    cases.push(unknown);
    rows.push(row);
    check_generated(&module, &cases, &rows, &scratch.0, true);
}

#[test]
fn large_catalog_reports_unsupported_required_code_before_optional_candidates() {
    let scratch = native::Scratch::new();
    let bytes = build(&scratch, 600, "ret", "hlt");
    let error = module_ir::lift_elf(
        &bytes,
        "fixture",
        LinkedOptions {
            load_bias: 0,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(
        error.0.contains("late") && error.0.contains("opcode f4"),
        "{error}"
    );
}

#[test]
fn required_call_closure_retains_its_materialization_bound() {
    let scratch = native::Scratch::new();
    let source = scratch.0.join("chain.S");
    let binary = scratch.0.join("chain");
    let mut assembly = String::from(
        ".text\n.globl fixture\n.type fixture,@function\nfixture:\ncall chain_0\nret\n.size fixture,.-fixture\n",
    );
    for index in 0..513 {
        writeln!(
            assembly,
            ".globl chain_{index}\n.type chain_{index},@function\nchain_{index}:"
        )
        .unwrap();
        if index == 512 {
            writeln!(assembly, "xor %eax,%eax\nret").unwrap();
        } else {
            writeln!(assembly, "call chain_{}\nret", index + 1).unwrap();
        }
        writeln!(assembly, ".size chain_{index},.-chain_{index}").unwrap();
    }
    assembly.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    std::fs::write(&source, assembly).unwrap();
    module_fixture::build("cc", &source, &binary, "-O2", false);
    let bytes = std::fs::read(binary).unwrap();
    let error = module_ir::lift_elf(
        &bytes,
        "fixture",
        LinkedOptions {
            load_bias: 0,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(error.0.contains("required function limit"), "{error}");
}

#[test]
fn optional_callback_coverage_respects_live_pointers_and_exact_entries() {
    let scratch = native::Scratch::new();
    let bytes = build_linked(
        &scratch,
        600,
        "lea noise_3(%rip),%rcx\nmov $41,%eax\nret",
        "lea noise_1+1(%rip),%rcx\nlea noise_2(%rip),%ecx\nlea noise_0(%rip),%rax\n\
         mov %rax,8(%rdi)\ncall *8(%rdi)\nret",
        true,
    );
    let options = LinkedOptions {
        load_bias: 0x10000,
        ..Default::default()
    };
    let baseline = module_ir::lift_elf(&bytes, "fixture", options).unwrap();
    let entry = baseline.program.entry();
    let module = module_ir::lift_selected(
        &bytes,
        Selection::Address(entry - options.load_bias),
        options,
        Coverage::FollowCallbacks,
    )
    .unwrap();
    assert_eq!(module.program.functions().len(), 3);
    let address = |name| {
        linked_elf::load(&bytes, name, options)
            .unwrap()
            .image
            .function
            .address
    };
    let callback = address("noise_0");
    let other = address("noise_3");
    let direct = Case {
        input: [0; 4],
        pc: entry,
        budget: 32,
        patch: None,
    };
    assert_eq!(
        expected(&baseline, &direct).1,
        Status::UnknownTarget(callback)
    );
    assert_eq!(expected(&module, &direct).1, Status::Returned(42));

    let mut cases = Vec::new();
    let mut rows = Vec::new();
    for (input, stop) in [
        ([0; 4], Status::Returned(42)),
        ([1, callback, 0, 0], Status::Returned(42)),
        ([1, other, 0, 0], Status::UnknownTarget(other)),
        ([1, callback + 1, 0, 0], Status::UnknownTarget(callback + 1)),
    ] {
        for budget in [0, 4, 8, 9, 10, 12, 32] {
            let case = Case {
                input,
                budget,
                pc: entry,
                patch: None,
            };
            let (row, status) = expected(&module, &case);
            if budget == 32 {
                assert_eq!(status, stop);
            }
            cases.push(case);
            rows.push(row);
        }
    }
    check_generated(&module, &cases, &rows, &scratch.0, true);
    let cli = |args: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_nirvana"))
            .arg(scratch.0.join("original"))
            .arg("--follow-callbacks")
            .args(args)
            .output()
            .unwrap()
    };
    let named = cli(&["--symbol", "fixture", "--emit", "module-ir"]);
    assert!(named.status.success());
    assert!(String::from_utf8_lossy(&named.stdout).contains("noise_0"));
    let at = cli(&[
        "--entry",
        &format!("{:#x}", entry - options.load_bias),
        "--emit",
        "module-ir",
    ]);
    assert!(at.status.success());
    assert_eq!(named.stdout, at.stdout);
    let wrong = cli(&["--symbol", "fixture", "--emit", "ir"]);
    assert!(!wrong.status.success());
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("--follow-callbacks requires"));
}

#[test]
fn unsupported_or_over_budget_callback_sets_leave_required_code_available() {
    let scratch = native::Scratch::new();
    let options = LinkedOptions {
        load_bias: 0,
        ..Default::default()
    };
    let lift = |bytes: &[u8]| {
        module_ir::lift_selected(
            bytes,
            Selection::Name("fixture"),
            options,
            Coverage::FollowCallbacks,
        )
        .unwrap()
    };
    for (count, filler, n, reason) in [
        (600, "hlt", 1, "opcode f4"),
        (600, "ret", 17, "candidate set exceeds"),
        (2, ".space 17000\nret", 2, "candidate set exceeds"),
    ] {
        let mut late = String::new();
        for i in 0..n {
            writeln!(late, "lea noise_{i}(%rip),%rax").unwrap();
        }
        late.push_str("mov $41,%eax\nret");
        let module = lift(&build(&scratch, count, filler, &late));
        assert_eq!(module.program.functions().len(), 2);
        assert_eq!(
            module
                .rejected_functions
                .iter()
                .filter(|(name, why)| name.starts_with("noise_") && why.contains(reason))
                .count(),
            n
        );
        let case = Case {
            input: [0; 4],
            pc: module.program.entry(),
            budget: 64,
            patch: None,
        };
        assert_eq!(expected(&module, &case).1, Status::Returned(42));
    }
}
