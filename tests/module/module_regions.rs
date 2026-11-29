//! Physical code regions share machine state and use edges, without call ABI effects.
use crate::support::{module_fixture, native};
use module_fixture::{Case, check_generated_with_memory, expected_with_state, prepare_with_state};
use nirvana::{
    linked_elf::LinkedOptions,
    module_ir::{self, Instruction, Limits, RejectImports, Status},
};

const ASSEMBLY: &str = r#"
.text
.globl fixture
.type fixture,@function
fixture:
    mov (%rdi),%rcx
    xor %eax,%eax
.Lloop:
    test %rcx,%rcx
    jz .Ldone
    test $1,%cl
    jnz odd_region
    add %rcx,%rax
    dec %rcx
    jmp .Lloop
.Ldone:
    mov %rax,8(%rdi)
    ret
.size fixture,.-fixture
.section .text.unlikely,"ax",@progbits
.globl odd_region
.type odd_region,@function
odd_region:
    cmpq $0,24(%rdi)
    jne fault_region
    add %rcx,%rax
    dec %rcx
    cmp $4,%rcx
    je extra_region
    jmp .Lloop
.size odd_region,.-odd_region
.globl extra_region
.type extra_region,@function
extra_region:
    add $7,%rax
    jmp .Lloop
.size extra_region,.-extra_region
.globl fault_region
.type fault_region,@function
fault_region:
    mov 24(%rdi),%rdx
    mov (%rdx),%rax
    ret
.size fault_region,.-fault_region
.section .note.GNU-stack,"",@progbits
"#;

#[test]
fn disjoint_regions_and_interior_backedges_preserve_native_results_and_full_c_state() {
    let scratch = native::Scratch::new();
    let source = scratch.0.join("regions.S");
    std::fs::write(&source, ASSEMBLY).unwrap();
    for pie in [false, true] {
        let directory = scratch.0.join(if pie { "pie" } else { "fixed" });
        std::fs::create_dir(&directory).unwrap();
        let binary = directory.join("original");
        module_fixture::build("cc", &source, &binary, "-O2", pie);
        let module = module_ir::lift_elf(
            &std::fs::read(&binary).unwrap(),
            "fixture",
            LinkedOptions {
                load_bias: if pie { 0x10000 } else { 0 },
                stack_size: 4096,
            },
        )
        .unwrap();
        let selected: Vec<_> = module
            .program
            .functions()
            .iter()
            .filter(|f| {
                matches!(
                    f.name.as_str(),
                    "fixture" | "odd_region" | "extra_region" | "fault_region"
                )
            })
            .collect();
        assert_eq!(selected.len(), 4);
        let transfers: Vec<_> = module
            .program
            .instructions()
            .iter()
            .filter(|i| matches!(i, Instruction::ConditionalTransfer { .. }))
            .collect();
        assert_eq!(transfers.len(), 3);
        assert!(selected.iter().any(|f| f.address < module.program.entry()));
        for count in (0..=12u64).chain([129]) {
            let input = format!("{count} 13 17 0\n");
            let actual =
                native::run_output(&binary, Some(&input), std::time::Duration::from_secs(5));
            assert!(actual.status.success());
            let words: Vec<u64> = String::from_utf8(actual.stdout)
                .unwrap()
                .split_whitespace()
                .map(|v| v.parse().unwrap())
                .collect();
            let sum = count * (count + 1) / 2 + if count >= 5 { 7 } else { 0 };
            assert_eq!(words, [sum, count, sum, 17, 0]);
        }
        let analysis = nirvana::module_values::analyze(&module.program).unwrap();
        for function in &analysis.functions {
            if matches!(function.function.name.as_str(), "fixture" | "odd_region") {
                let values = function.result.as_ref().unwrap();
                assert!(values.memory_projection().is_some());
                assert!(values.boundaries().iter().any(|b| matches!(
                    b.kind,
                    nirvana::module_values::BoundaryKind::ConditionalTail { .. }
                ) && b.outputs.is_empty()
                    && b.call_contract.is_none()));
            }
        }
        let initial = module.initial_registers();
        for instruction in &transfers {
            let Instruction::ConditionalTransfer {
                address,
                size,
                target,
                ..
            } = instruction
            else {
                unreachable!()
            };
            let mut poisoned = initial.clone();
            poisoned[4] = u64::MAX;
            for budget in [0, 1] {
                let report = module
                    .program
                    .run_from(
                        *address,
                        &poisoned,
                        module.image.memory_base,
                        &module.image.memory,
                        Limits {
                            instructions: budget,
                            imports: 0,
                        },
                        &mut RejectImports,
                    )
                    .unwrap();
                assert!(matches!(report.status, Status::Suspended(_)));
                assert_eq!(report.state.registers, poisoned);
                assert_eq!(report.state.memory, module.image.memory);
                if budget == 0 {
                    assert_eq!(report.pc, *address);
                } else {
                    assert!([*target, address + u64::from(*size)].contains(&report.pc));
                }
            }
        }
        let mut cases = Vec::new();
        // Exercise repeated region exits and reentries beyond a short loop.
        cases.push(Case {
            input: [129, 13, 17, 0],
            pc: module.program.entry(),
            budget: 5000,
            patch: None,
        });
        for input in [
            [0, 13, 17, 0],
            [5, 13, 17, 0],
            [8, 13, 17, 0],
            [1, 13, 17, u64::MAX],
        ] {
            cases.push(Case {
                input,
                pc: module.program.entry(),
                budget: 200,
                patch: None,
            });
            for instruction in module.program.instructions().iter().filter(|i| {
                selected
                    .iter()
                    .any(|f| f.address <= i.address() && i.address() < f.address + f.size)
            }) {
                for budget in [0, 1, 2, 8] {
                    cases.push(Case {
                        input,
                        pc: instruction.address(),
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
            if case.pc == module.program.entry() && case.budget >= 200 {
                if case.input[3] == 0 {
                    let n = case.input[0];
                    assert_eq!(
                        status,
                        Status::Returned(n * (n + 1) / 2 + if n >= 5 { 7 } else { 0 })
                    );
                } else {
                    assert!(matches!(status, Status::Fault(_)));
                }
            }
            let (registers, memory) = prepare_with_state(&module, case, Some(&initial));
            let report = module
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
            memories.push(report.state.memory);
            rows.push(row);
        }
        check_generated_with_memory(&module, &cases, &rows, &memories, &directory, &initial);
        let shallow = directory.join("depth-one");
        std::fs::create_dir(&shallow).unwrap();
        module_fixture::check_generated_with_state(
            &module,
            &cases[..1],
            &rows[..1],
            &shallow,
            true,
            &[1],
            Some(&initial),
        );
    }
}

#[test]
fn region_edges_require_decoded_targets_and_independently_defined_flags() {
    for (hot, cold, expected) in [
        (
            "test %eax,%eax\nje other+1\nret",
            "mov $42,%eax\nret",
            "decoded instruction boundary",
        ),
        ("je other\nret", "mov $42,%eax\nret", "flags"),
        (
            "test %eax,%eax\nje other\nret",
            "je .Lcold_end\nnop\n.Lcold_end:\nret",
            "flags",
        ),
        ("test %eax,%eax\nje other", "ret", "in-region fallthrough"),
    ] {
        let scratch = native::Scratch::new();
        let source = scratch.0.join("invalid.S");
        let binary = scratch.0.join("original");
        std::fs::write(&source, format!(".text\n.globl fixture\n.type fixture,@function\nfixture:\n{hot}\n.size fixture,.-fixture\n.section .text.unlikely,\"ax\",@progbits\n.globl other\n.type other,@function\nother:\n{cold}\n.size other,.-other\n.section .note.GNU-stack,\"\",@progbits\n")).unwrap();
        module_fixture::build("cc", &source, &binary, "-O2", false);
        let error = module_ir::lift_elf(
            &std::fs::read(binary).unwrap(),
            "fixture",
            LinkedOptions {
                load_bias: 0,
                stack_size: 4096,
            },
        )
        .unwrap_err();
        assert!(error.0.contains(expected), "{error}");
    }
}
