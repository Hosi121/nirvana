use crate::support::module_fixture;
use crate::support::native;
use module_fixture::{Case, build, check_generated_at_depths, expected, state_address};
use nirvana::ir::Control;
use nirvana::linked_elf::LinkedOptions;
use nirvana::module_ir::{self, Instruction, Module, Status};
use nirvana::{module_outline, module_tail_dispatch as tails};

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3 and run with --include-ignored"]
fn guarded_dispatch_choice_covers_mutable_tables_and_has_negative_controls() {
    let solver = std::env::var_os("NIRVANA_Z3").unwrap_or_else(|| "z3".into());
    let model =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/models/guarded_dispatch.smt2");
    let output = std::process::Command::new(solver)
        .args(["-T:10", "-smt2"])
        .arg(model)
        .output()
        .unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{text}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!text.contains("error"), "{text}");
    let results: Vec<_> = text
        .lines()
        .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
        .collect();
    assert_eq!(
        results,
        ["unsat", "sat", "sat", "unsat", "sat", "sat"],
        "{text}"
    );
    println!("{text}");
}

fn module(scratch: &native::Scratch, pie: bool) -> Module {
    module_variant(scratch, pie, false)
}

fn module_variant(scratch: &native::Scratch, pie: bool, all_reachable: bool) -> Module {
    let source = scratch.0.join("tail.S");
    let binary = scratch.0.join("original");
    let assembly = r#"
.text
.globl fixture
.type fixture,@function
fixture:
    mov (%rdi),%rax
    and $1,%eax
    testq $2,(%rdi)
    jne bridge
    lea table(%rip),%rdx
    notrack jmp *(%rdx,%rax,8)
case0:
    addq $1,8(%rdi)
    .rept 80
    nop
    .endr
    mov 8(%rdi),%rax
    ret
case1:
    mov $2,%eax
    jmp shared
bridge:
    mov $9,%eax
shared:
    addq %rax,8(%rdi)
    mov 8(%rdi),%rax
    ret
.size fixture,.-fixture
.globl tail_foreign
.type tail_foreign,@function
tail_foreign:
    addq $77,8(%rdi)
    mov 8(%rdi),%rax
    ret
.size tail_foreign,.-tail_foreign
.data
.align 8
table:
    .quad case0,case1
.section .note.GNU-stack,"",@progbits
"#;
    let assembly = if all_reachable {
        assembly.replace(
            "    and $1,%eax",
            "    cmp $2,%rax\n    je case0\n    cmp $3,%rax\n    je case1\n    and $1,%eax",
        )
    } else {
        assembly.to_owned()
    };
    let assembly = if pie {
        assembly.replace(
            "    notrack jmp *(%rdx,%rax,8)",
            "    mov (%rdx,%rax,8),%rax\n    notrack jmp *%rax",
        )
    } else {
        assembly
    };
    std::fs::write(&source, assembly).unwrap();
    build("cc", &source, &binary, "-O2", pie);
    module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: if pie { 0x20000 } else { 0 },
            stack_size: 4096,
        },
    )
    .unwrap()
}

#[test]
fn tail_guards_are_checked_against_original_pcs_and_first_reentry_labels() {
    let scratch = native::Scratch::new();
    let m = module(&scratch, false);
    let outline = module_outline::recover(&m.program).unwrap();
    let plan = tails::recover(&m, &outline).unwrap();
    let evidence = tails::validate(&m.program, &outline, &plan).unwrap();
    assert_eq!((evidence.transfers, evidence.cases), (1, 2));
    let (&branch, transfer) = plan.transfers.iter().next().unwrap();
    let (&target, &label) = transfer.cases.iter().next().unwrap();
    let foreign = m
        .program
        .functions()
        .iter()
        .find(|f| f.name == "tail_foreign")
        .unwrap()
        .address;
    let mut invalid = plan.clone();
    invalid
        .transfers
        .get_mut(&branch)
        .unwrap()
        .cases
        .insert(target, label + 1);
    assert!(tails::validate(&m.program, &outline, &invalid).is_err());
    for bad in [target + 1, foreign, 0] {
        let mut invalid = plan.clone();
        let t = invalid.transfers.get_mut(&branch).unwrap();
        t.cases.clear();
        t.cases.insert(bad, label);
        assert!(tails::validate(&m.program, &outline, &invalid).is_err());
    }
    let mut invalid = plan.clone();
    invalid.transfers.get_mut(&branch).unwrap().function = foreign;
    assert!(tails::validate(&m.program, &outline, &invalid).is_err());
    let mut invalid = plan.clone();
    let transfer = invalid.transfers.remove(&branch).unwrap();
    invalid.transfers.insert(m.program.entry(), transfer);
    assert!(tails::validate(&m.program, &outline, &invalid).is_err());
    let mut invalid = plan.clone();
    invalid.transfers.get_mut(&branch).unwrap().cases.clear();
    assert!(tails::validate(&m.program, &outline, &invalid).is_err());
    let mut bad_outline = outline.clone();
    let f = bad_outline
        .functions
        .iter_mut()
        .find(|f| f.function.address == m.program.entry())
        .unwrap();
    f.resumes.insert(target, label + 1);
    assert!(tails::validate(&m.program, &bad_outline, &plan).is_err());

    // Advisory metadata may be stale or forged. Only safe decoded PCs can be
    // selected; mutable table bytes are still evaluated at execution time.
    let mut hints = m.clone();
    hints.jump_tables[0].entries[0].target = foreign;
    let filtered = tails::recover(&hints, &outline).unwrap();
    assert!(
        filtered
            .transfers
            .values()
            .all(|t| !t.cases.contains_key(&foreign))
    );
    let mut hints = m.clone();
    let table = &mut hints.jump_tables[0];
    for i in m
        .program
        .instructions()
        .iter()
        .filter(|i| (m.program.entry()..m.program.entry() + 200).contains(&i.address()))
    {
        table.entries.push(nirvana::jump_tables::Entry {
            address: table.table,
            target: i.address(),
        });
    }
    let capped = tails::recover(&hints, &outline).unwrap();
    assert_eq!(
        capped.transfers[&branch].cases.len(),
        tails::MAX_CASES_PER_TRANSFER
    );
    let mut invalid = capped.clone();
    invalid
        .transfers
        .get_mut(&branch)
        .unwrap()
        .cases
        .insert(foreign, 0);
    assert!(tails::validate(&m.program, &outline, &invalid).is_err());
    let mut hints = m.clone();
    hints.jump_tables = vec![hints.jump_tables[0].clone(); 8193];
    assert!(
        tails::recover(&hints, &outline)
            .unwrap()
            .transfers
            .is_empty()
    );
}

#[test]
fn identical_key_guards_share_their_body_and_only_residual_targets_use_the_footer() {
    let scratch = native::Scratch::new();
    let mut m = module(&scratch, true);
    let table = &mut m.jump_tables[0];
    let first = table.entries[0].target;
    table.entries.push(nirvana::jump_tables::Entry {
        address: table.entries[0].address + 24,
        target: first,
    });
    for output in [
        nirvana::module_readable::emit_c(&m).unwrap(),
        nirvana::module_readable::emit_c_with_locals(&m).unwrap(),
    ] {
        let dispatch = output.code.split_once("switch (nv_key_").unwrap().1;
        let (keyed, rest) = dispatch.split_once("switch (nv_target)").unwrap();
        let labels: Vec<_> = keyed
            .lines()
            .map(str::trim)
            .filter(|s| s.starts_with("case "))
            .collect();
        assert_eq!(
            labels,
            [
                "case UINT64_C(0):",
                "case UINT64_C(3):",
                "case UINT64_C(1):"
            ]
        );
        assert_eq!(
            keyed
                .matches(&format!("if (nv_target == UINT64_C({first:#x}))"))
                .count(),
            1
        );
        assert!(keyed.contains("goto nv_step_"));
        let fallback = rest.split_once("default:").unwrap().0;
        assert_eq!(fallback.matches("case UINT64_C(").count(), 2);
        assert_eq!(fallback.matches("goto nv_resume;").count(), 1);
        assert!(!fallback.contains("goto nv_step_"));
    }
}

#[test]
fn guarded_and_residual_tail_paths_match_full_state_at_host_depth_boundaries() {
    for pie in [false, true] {
        let scratch = native::Scratch::new();
        let mut m = module(&scratch, pie);
        let start = m.program.entry();
        let root = m
            .program
            .functions()
            .iter()
            .find(|f| f.address == start)
            .unwrap();
        let end = start + root.size;
        let bridge = m
            .program
            .instructions()
            .iter()
            .find_map(|i| match i {
                Instruction::Core(i) if (start..end).contains(&i.address) => {
                    if let Control::Branch { target, .. } = i.control {
                        Some(target)
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .unwrap();
        let foreign = m
            .program
            .functions()
            .iter()
            .find(|f| f.name == "tail_foreign")
            .unwrap()
            .address;
        let table = &m.jump_tables[0];
        let (slot, case0, case1, branch) = (
            table.entries[0].address,
            table.entries[0].target,
            table.entries[1].target,
            table.branch,
        );
        assert!(!table.targets().contains(&bridge));
        assert_eq!(table.read_sites[0].instruction == branch, !pie);
        let mut cases = Vec::new();
        for input in [
            [0, 17, 23, 0],
            [1, 17, 23, 0],
            [2, 17, 23, 0],
            [3, u64::MAX, 0, 0],
        ] {
            let case = Case {
                input,
                pc: start,
                budget: 1000,
                patch: None,
            };
            let (row, status) = expected(&m, &case);
            assert!(matches!(status, Status::Returned(_)));
            let want = input[1].wrapping_add(if input[0] & 2 != 0 {
                9
            } else {
                (input[0] & 1) + 1
            });
            assert_eq!(row[0], want);
            assert_eq!(row[2], want);
            cases.push(case);
        }
        for budget in 0..100 {
            cases.push(Case {
                input: [0, 17, 23, 0],
                pc: start,
                budget,
                patch: None,
            });
        }
        for instruction in m
            .program
            .instructions()
            .iter()
            .filter(|i| (start..end).contains(&i.address()))
        {
            cases.push(Case {
                input: [0, 17, 23, 0],
                pc: instruction.address(),
                budget: 4,
                patch: None,
            });
        }
        for target in [
            case0,
            case1,
            bridge,
            foreign,
            start,
            state_address(&m),
            case0 + 1,
            0,
        ] {
            let case = Case {
                input: [0, 17, 23, 0],
                pc: start,
                budget: 250,
                patch: Some((slot, target, 8)),
            };
            let (row, status) = expected(&m, &case);
            if [case0, case1, bridge, foreign].contains(&target) {
                assert!(matches!(status, Status::Returned(_)));
            }
            if target == bridge {
                assert_eq!(row[2], 26);
            }
            if target == foreign {
                assert_eq!(row[2], 94);
            }
            if [state_address(&m), case0 + 1, 0].contains(&target) {
                assert!(matches!(status,Status::UnknownTarget(pc) if pc==target));
            }
            if target == start {
                assert!(matches!(
                    status,
                    Status::Suspended(module_ir::Limit::Instructions)
                ));
            }
            cases.push(case);
        }
        // A valid extra hint can turn an actual internal cycle into a local
        // branch. Its meaning is still determined by the guest table bytes.
        m.jump_tables[0].entries.push(nirvana::jump_tables::Entry {
            address: slot + 16,
            target: start,
        });
        let readable = nirvana::module_readable::emit_c(&m).unwrap();
        let locals = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
        // case1 computes a new RAX in register-only code and rejoins
        // the directly reachable bridge. The shared add must reload RAX.
        assert!(locals.report.register_only_steps > 0);
        assert_eq!(locals.report.local_fallback_functions, 0);
        assert!(locals.report.resume_bindings > 0);
        for output in [&readable, &locals] {
            assert_eq!(output.report.guarded_tail_transfers, 1);
            assert_eq!(output.report.guarded_tail_cases, 3);
            assert!(output.code.contains("switch (nv_target)"));
            assert_eq!(output.report.selector_snapshots, 1);
            assert_eq!(output.report.selector_switches, 1);
            assert!(output.code.contains("switch (nv_key_"));
        }
        let rows: Vec<_> = cases.iter().map(|c| expected(&m, c).0).collect();
        let count = check_generated_at_depths(&m, &cases, &rows, &scratch.0, true, &[1, 2, 64]);
        println!(
            "guarded tails PIE={pie}:{} state inputs, {count} generated depth/optimization comparisons",
            cases.len()
        );
        // Removing all hints only changes the chosen fast paths.
        m.jump_tables.clear();
        assert_eq!(
            nirvana::module_readable::emit_c(&m)
                .unwrap()
                .report
                .guarded_tail_transfers,
            0
        );
        let directory = scratch.0.join("no-hints");
        std::fs::create_dir(&directory).unwrap();
        check_generated_at_depths(&m, &cases, &rows, &directory, true, &[1]);
        assert!(cases.iter().any(|c| c.pc == branch));
    }
}

#[test]
fn recovered_local_bindings_retain_the_original_dispatch_path() {
    let scratch = native::Scratch::new();
    let m = module_variant(&scratch, false, true);
    let values = nirvana::module_values::analyze(&m.program).unwrap();
    let locals = nirvana::module_local_plan::recover(&m.program, &values).unwrap();
    let function = locals
        .functions
        .iter()
        .find(|f| f.address == m.program.entry())
        .unwrap();
    assert!(function.result.is_ok(), "{:?}", function.result);
    assert_eq!(
        nirvana::module_readable::emit_c(&m)
            .unwrap()
            .report
            .guarded_tail_transfers,
        1
    );
    assert_eq!(
        nirvana::module_readable::emit_c_with_locals(&m)
            .unwrap()
            .report
            .guarded_tail_transfers,
        0
    );
    let mut cases = Vec::new();
    for key in 0..5 {
        for budget in [4, 7, 90, 200] {
            cases.push(Case {
                input: [key, 17, 23, 0],
                pc: m.program.entry(),
                budget,
                patch: None,
            });
        }
    }
    let rows: Vec<_> = cases.iter().map(|c| expected(&m, c).0).collect();
    check_generated_at_depths(&m, &cases, &rows, &scratch.0, true, &[1, 2, 64]);
}

#[test]
fn selector_witnesses_require_purity_owned_producers_and_checked_case_labels() {
    let scratch = native::Scratch::new();
    let m = module(&scratch, true);
    let outline = module_outline::recover(&m.program).unwrap();
    let tail = tails::recover(&m, &outline).unwrap();
    let plan = nirvana::module_switch_keys::recover(&m, &outline, &tail).unwrap();
    assert_eq!(plan.snapshots.len(), 1);
    nirvana::module_switch_keys::validate(&m.program, &outline, &tail, &plan).unwrap();
    for expression in [
        nirvana::ir::Expr::load(nirvana::ir::Expr::Const(0), nirvana::ir::Width::U64),
        nirvana::ir::Expr::Register(nirvana::ir::Reg(80)),
    ] {
        let mut bad = plan.clone();
        bad.snapshots[0].address = expression;
        assert!(nirvana::module_switch_keys::validate(&m.program, &outline, &tail, &bad).is_err());
    }
    let mut bad = plan.clone();
    bad.snapshots[0].producer += 1;
    assert!(nirvana::module_switch_keys::validate(&m.program, &outline, &tail, &bad).is_err());
    let branch = *plan.branches.keys().next().unwrap();
    let mut bad = plan.clone();
    bad.branches.get_mut(&branch).unwrap()[0].snapshot = usize::MAX;
    assert!(nirvana::module_switch_keys::validate(&m.program, &outline, &tail, &bad).is_err());
    let mut bad = plan.clone();
    let use_ = &mut bad.branches.get_mut(&branch).unwrap()[0];
    let key = *use_.cases.keys().next().unwrap();
    *use_.cases.get_mut(&key).unwrap() += 1;
    assert!(nirvana::module_switch_keys::validate(&m.program, &outline, &tail, &bad).is_err());
    // A false case-value association remains safe because a selected case
    // must additionally match the actual target PC.
    let mut stale = plan.clone();
    let use_ = &mut stale.branches.get_mut(&branch).unwrap()[0];
    let key = *use_.cases.keys().next().unwrap();
    let label = use_.cases.remove(&key).unwrap();
    use_.cases.insert((99, key.1), label);
    nirvana::module_switch_keys::validate(&m.program, &outline, &tail, &stale).unwrap();
}

#[test]
fn region_guard_keeps_mutated_targets_and_rejects_erased_tests() {
    use nirvana::{
        codegen::module_region,
        ir::{Expr, Program},
        structure::StructuredFunction,
        structure_verify,
    };
    let scratch = native::Scratch::new();
    for pie in [false, true] {
        let m = module(&scratch, pie);
        let region = module_region::recover(&m).unwrap();
        let p = region.program();
        let table = &m.jump_tables[0];
        let branch = table.branch;
        let mut instructions = p.instructions().to_vec();
        let Control::Jump(test) = instructions
            .iter()
            .find(|i| i.address == branch)
            .unwrap()
            .control
        else {
            panic!()
        };
        let Control::Branch { condition, .. } = &mut instructions
            .iter_mut()
            .find(|i| i.address == test)
            .unwrap()
            .control
        else {
            panic!()
        };
        *condition = Expr::Const(1);
        let broken = Program::new(m.program.entry(), p.register_count(), instructions).unwrap();
        let tree = StructuredFunction::recover(&broken).unwrap();
        assert!(structure_verify::validate(p, tree.body()).is_err());
        let outside = state_address(&m);
        for target in [table.entries[0].target, table.entries[1].target, outside] {
            let case = Case {
                pc: m.program.entry(),
                input: [0, 8, 0, 0],
                budget: 256,
                patch: Some((table.table, target, 8)),
            };
            let (mut regs, mem) = module_fixture::prepare_with_state(&m, &case, None);
            regs.push(0);
            let result = p
                .execute_with_memory(&regs, m.image.memory_base, &mem, 256)
                .unwrap();
            let slot = m.image.memory_offset(outside + 8, 8).unwrap();
            let updated = u64::from_le_bytes(result.memory[slot..slot + 8].try_into().unwrap());
            if target == outside {
                assert_eq!(result.value, outside);
                assert_eq!(result.memory, mem);
            } else {
                assert_eq!(
                    updated,
                    if target == table.entries[0].target {
                        9
                    } else {
                        10
                    }
                );
            }
        }
    }
}
