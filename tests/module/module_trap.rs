//! UD2 is a terminal architectural event, including inside a called function.
use crate::support::{module_fixture, native};
use module_fixture::{Case, check_generated_with_memory, expected_with_state, prepare_with_state};
use nirvana::{
    linked_elf::LinkedOptions,
    module_ir::{self, Instruction, Limits, RejectImports, Status},
};
use std::os::unix::{fs::PermissionsExt, process::ExitStatusExt};

const ASSEMBLY: &str = r#"
.text
.globl fixture
.type fixture,@function
fixture:
    testq $1,(%rdi)
    jnz good
    movq $17,8(%rdi)
    call trapped
    movq $99,24(%rdi)
good:
    mov $42,%eax
    ret
.size fixture,.-fixture
.globl trapped
.type trapped,@function
trapped:
    movq $23,16(%rdi)
    ud2
    .byte 0x0f,0xff
.size trapped,.-trapped
.section .note.GNU-stack,"",@progbits
"#;

#[test]
fn ud2_preserves_fault_pc_state_and_budget_across_all_c_backends() {
    let scratch = native::Scratch::new();
    let source = scratch.0.join("trap.S");
    let binary = scratch.0.join("no-core.native");
    std::fs::write(&source, ASSEMBLY).unwrap();
    module_fixture::build("cc", &source, &binary, "-O2", false);
    // Restrict core files in the child process rather than altering test limits.
    let oracle = scratch.0.join("no-core");
    std::fs::write(&oracle, "#!/bin/sh\nulimit -c 0\nexec \"$0.native\"\n").unwrap();
    std::fs::set_permissions(&oracle, std::fs::Permissions::from_mode(0o700)).unwrap();
    let native_trap = native::run_output(
        &oracle,
        Some("0 5 7 11\n"),
        std::time::Duration::from_secs(5),
    );
    assert_eq!(native_trap.status.signal(), Some(4));
    let native_return = native::run_output(
        &oracle,
        Some("1 5 7 11\n"),
        std::time::Duration::from_secs(5),
    );
    assert!(native_return.status.success());
    assert_eq!(
        String::from_utf8(native_return.stdout)
            .unwrap()
            .split_whitespace()
            .collect::<Vec<_>>(),
        ["42", "1", "5", "7", "11"]
    );
    let module = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            ..Default::default()
        },
    )
    .unwrap();
    let trap = module
        .program
        .instructions()
        .iter()
        .find(|i| matches!(i, Instruction::InvalidOpcode { .. }))
        .unwrap()
        .address();
    assert!(
        !module
            .program
            .instructions()
            .iter()
            .any(|i| i.address() == trap + 2)
    );
    let values = nirvana::module_values::analyze(&module.program).unwrap();
    let trapped = values
        .functions
        .iter()
        .find(|f| f.function.name == "trapped")
        .unwrap()
        .result
        .as_ref()
        .unwrap();
    assert!(trapped.boundaries().iter().any(|b| b.kind
        == nirvana::module_values::BoundaryKind::InvalidOpcode
        && b.target_reads.is_empty()
        && b.outputs.is_empty()));
    let initial = module.initial_registers();
    let mut cases = Vec::new();
    for input in [[0, 5, 7, 11], [1, 5, 7, 11]] {
        cases.push(Case {
            input,
            pc: module.program.entry(),
            budget: 32,
            patch: None,
        });
        let addresses = module
            .program
            .instructions()
            .iter()
            .filter(|i| {
                module.program.functions().iter().any(|f| {
                    matches!(f.name.as_str(), "fixture" | "trapped")
                        && f.address <= i.address()
                        && i.address() < f.address + f.size
                })
            })
            .map(Instruction::address);
        for pc in addresses {
            for budget in [0, 1, 2, 8] {
                cases.push(Case {
                    input,
                    pc,
                    budget,
                    patch: None,
                });
            }
        }
    }
    let mut rows = Vec::new();
    let mut memories = Vec::new();
    for case in &cases {
        let (row, status) = expected_with_state(&module, case, Some(&initial));
        if case.pc == module.program.entry() && case.budget == 32 {
            assert_eq!(
                status,
                if case.input[0] == 0 {
                    Status::InvalidOpcode
                } else {
                    Status::Returned(42)
                }
            );
            if case.input[0] == 0 {
                assert_eq!(&row[2..5], &[17, 23, 11]);
            }
        }
        if case.pc == trap && case.budget > 0 {
            assert_eq!(status, Status::InvalidOpcode);
            assert_eq!(row[6], trap);
            assert_eq!(row[7], 1);
        }
        let (registers, memory) = prepare_with_state(&module, case, Some(&initial));
        let state = module
            .program
            .run_from(
                case.pc,
                &registers,
                module.image.memory_base,
                &memory,
                Limits {
                    instructions: case.budget,
                    imports: 0,
                },
                &mut RejectImports,
            )
            .unwrap();
        memories.push(state.state.memory);
        rows.push(row);
    }
    check_generated_with_memory(&module, &cases, &rows, &memories, &scratch.0, &initial);
    let mut poisoned = initial.clone();
    poisoned[4] = u64::MAX;
    let stopped = module
        .program
        .run_from(
            trap,
            &poisoned,
            module.image.memory_base,
            &module.image.memory,
            Limits {
                instructions: 1,
                imports: 0,
            },
            &mut RejectImports,
        )
        .unwrap();
    assert_eq!(stopped.status, Status::InvalidOpcode);
    assert_eq!(stopped.state.registers, poisoned);
    assert_eq!(stopped.state.memory, module.image.memory);
}

#[test]
fn truncated_ud2_stays_a_decode_failure() {
    let scratch = native::Scratch::new();
    let source = scratch.0.join("truncated.S");
    let binary = scratch.0.join("original");
    std::fs::write(&source,".text\n.globl fixture\n.type fixture,@function\nfixture:\n.byte 0x0f\n.size fixture,.-fixture\n.section .note.GNU-stack,\"\",@progbits\n").unwrap();
    module_fixture::build("cc", &source, &binary, "-O2", false);
    assert!(
        module_ir::lift_elf(
            &std::fs::read(binary).unwrap(),
            "fixture",
            LinkedOptions {
                load_bias: 0,
                ..Default::default()
            }
        )
        .is_err()
    );
}
