//! Renderer contracts: portable C, actual named calls, and original checked state.
use crate::support::native;

use nirvana::linked_elf::LinkedOptions;
use nirvana::module_ir::{self, Limits, Module, Status};
use std::process::Command;

fn module(scratch: &native::Scratch, assembly: &str) -> Module {
    module_with_flags(scratch, assembly, &[])
}

fn module_with_flags(scratch: &native::Scratch, assembly: &str, flags: &[&str]) -> Module {
    let source = scratch.0.join("module.S");
    let executable = scratch.0.join("original");
    std::fs::write(
        &source,
        format!("{assembly}\n.section .note.GNU-stack,\"\",@progbits\n"),
    )
    .unwrap();
    let output = native::compile_output(
        Command::new("cc")
            .args(["-no-pie", "-Wl,--build-id=none"])
            .args(flags)
            .arg(source)
            .arg("-o")
            .arg(&executable),
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    module_ir::lift_elf(
        &std::fs::read(executable).unwrap(),
        "main",
        LinkedOptions {
            load_bias: 0,
            ..LinkedOptions::default()
        },
    )
    .unwrap()
}

fn compile(scratch: &native::Scratch, code: &str, opt: &str, depth: u32) -> std::path::PathBuf {
    let source = scratch.0.join("generated.c");
    let binary = scratch.0.join(format!("generated-{opt}-{depth}"));
    std::fs::write(&source, code).unwrap();
    let output = native::compile_output(
        Command::new("cc")
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", opt])
            .arg(format!("-DNV_HOST_DEPTH_LIMIT={depth}"))
            .arg(source)
            .arg("-o")
            .arg(&binary),
    );
    assert!(
        output.status.success(),
        "{opt} depth {depth}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    binary
}

fn harness(code: &str, body: &str) -> String {
    format!(
        "#define main nv_standalone_main\n{code}\n#undef main\n#include <assert.h>\nint main(void) {{\n{body}\nreturn 0;\n}}\n"
    )
}

fn run(binary: &std::path::Path) -> std::process::Output {
    native::run_output(binary, Some(""), std::time::Duration::from_secs(15))
}

fn state_harness(code: &str, module: &Module, budget: usize) -> String {
    let mut body = String::from("    struct nv_module *s=nv_create(); assert(s);\n");
    let mut registers = module.initial_registers();
    for (index, register) in registers.iter_mut().enumerate() {
        if index != 4 {
            *register = 0x83bd_2a01_0000_0000u64 + index as u64;
        }
    }
    for (index, value) in registers.iter().enumerate() {
        body.push_str(&format!("    s->r[{index}]=UINT64_C({value});\n"));
    }
    body.push_str(&format!(
        "    s->instructions_left=UINT64_C({budget}); s->imports_left=7;\n"
    ));
    body.push_str("    unsigned status=nv_run(s);\n    uint64_t metadata[]={status,s->pc,s->started,s->instructions_left,s->imports_left,s->fault_address,s->fault_width,s->fault_access};\n    assert(fwrite(metadata,sizeof(metadata),1,stdout)==1);\n    assert(fwrite(s->r,sizeof(s->r),1,stdout)==1);\n    assert(fwrite(s->memory,(size_t)s->size,1,stdout)==1);\n    free(s->memory); free(s);\n");
    harness(code, &body)
}

fn compare(module: &Module, scratch: &native::Scratch) -> nirvana::module_readable::COutput {
    let output = nirvana::module_readable::emit_c(module).unwrap();
    let mut registers = module.initial_registers();
    for (index, register) in registers.iter_mut().enumerate() {
        if index != 4 {
            *register = 0x83bd_2a01_0000_0000u64 + index as u64;
        }
    }
    let budget = 2000;
    let report = module
        .program
        .run(
            &registers,
            module.image.memory_base,
            &module.image.memory,
            Limits {
                instructions: budget,
                imports: 7,
            },
            &mut module_ir::RejectImports,
        )
        .unwrap();
    let (status, fault, width, access) = match report.status {
        Status::Returned(_) => (0, 0, 0, 0),
        Status::UnknownTarget(_) => (2, 0, 0, 0),
        Status::Suspended(module_ir::Limit::Instructions) => (4, 0, 0, 0),
        Status::Fault(fault) => (
            1,
            fault.address,
            fault.width,
            if fault.access == nirvana::ir::AccessKind::Read {
                1
            } else {
                2
            },
        ),
        ref other => panic!("unexpected interpreter outcome: {other:?}"),
    };
    let metadata = [
        status,
        report.pc,
        report.state.trace.len() as u64,
        (budget - report.state.trace.len()) as u64,
        7 - report.imports as u64,
        fault,
        width,
        access,
    ];
    let mut expected: Vec<u8> = metadata.iter().flat_map(|v| v.to_le_bytes()).collect();
    expected.extend(report.state.registers.iter().flat_map(|v| v.to_le_bytes()));
    expected.extend(&report.state.memory);
    for opt in ["-O0", "-O2"] {
        let flat = state_harness(
            &nirvana::module_emit::emit_c(module).unwrap(),
            module,
            budget,
        );
        let actual = run(&compile(scratch, &flat, opt, 64));
        assert!(
            actual.status.success(),
            "{}",
            String::from_utf8_lossy(&actual.stderr)
        );
        assert_eq!(actual.stdout, expected, "flat C versus Rust at {opt}");
        for depth in [1, 2, 64] {
            let code = state_harness(&output.code, module, budget);
            let actual = run(&compile(scratch, &code, opt, depth));
            assert!(
                actual.status.success(),
                "{opt} depth {depth}: {}",
                String::from_utf8_lossy(&actual.stderr)
            );
            assert_eq!(actual.stdout.len(), expected.len());
            let first = actual
                .stdout
                .iter()
                .zip(&expected)
                .position(|(a, b)| a != b);
            assert_eq!(
                first, None,
                "structured C versus Rust at {opt}, depth {depth}, byte {first:?}"
            );
        }
    }
    output
}

#[test]
fn named_calls_loops_indirect_tails_and_modified_returns_preserve_full_state() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    mov $5,%edi
    call factorial
    mov $3,%ecx
again:
    add $2,%eax
    sub $1,%ecx
    jne again
    lea tail(%rip),%rax
    call *%rax
    call altered
    mov $99,%eax
    ret
.size main,.-main
.type factorial,@function
factorial:
    cmp $1,%edi
    jbe base
    push %rdi
    sub $1,%edi
    call factorial
    pop %rdi
    imul %edi,%eax
    ret
base:
    mov $1,%eax
    ret
.size factorial,.-factorial
.type tail,@function
tail:
    jmp leaf
.size tail,.-tail
.type leaf,@function
leaf:
    mov $17,%eax
    ret
.size leaf,.-leaf
.type altered,@function
altered:
    lea answer(%rip),%rax
    mov %rax,(%rsp)
    ret
.size altered,.-altered
.type answer,@function
answer:
    mov $42,%eax
    ret
.size answer,.-answer
"#,
    );
    let output = compare(&module, &scratch);
    assert!(output.report.structured_functions >= 6);
    assert!(output.report.direct_calls >= 3);
    assert!(output.report.indirect_calls >= 1);
    assert!(output.code.contains("while (1)"));
    let plan = nirvana::module_outline::recover(&module.program).unwrap();
    let factorial = plan
        .functions
        .iter()
        .find(|f| f.function.name == "factorial")
        .unwrap();
    assert!(
        output
            .code
            .matches(&format!("{}(f);", factorial.c_name))
            .count()
            >= 3
    );
    let dispatch = output
        .code
        .split("static void nv_dispatch(struct nv_frame *f) {")
        .nth(1)
        .unwrap()
        .split("static unsigned nv_run")
        .next()
        .unwrap();
    assert!(!dispatch.contains("switch"));
    assert!(!dispatch.contains("nv_step("));
}

fn with_irreducible_tail(scratch: &native::Scratch, prefix: &str) -> Module {
    module(scratch, &irreducible(prefix))
}

fn irreducible(prefix: &str) -> String {
    format!(
        r#"
.text
.globl main
.type main,@function
main:
{prefix}
rest:
    mov $3,%ecx
    test %edi,%edi
    jz right
left:
    add $1,%eax
    jmp join
right:
    add $2,%eax
join:
    sub $1,%ecx
    jz done
    test %eax,%eax
    jnz left
    jmp right
done:
    mov $3,%ecx
    test %edi,%edi
    jz second_right
second_left:
    add $1,%eax
    jmp second_join
second_right:
    add $2,%eax
second_join:
    sub $1,%ecx
    jz all_done
    test %eax,%eax
    jnz second_left
    jmp second_right
all_done:
    jmp "function*/??/name"
.size main,.-main
.type "function*/??/name",@function
"function*/??/name":
    xor %eax,%eax
    ret
.size "function*/??/name",.-"function*/??/name"
"#
    )
}

#[test]
fn shared_writeback_names_preserve_step_entry_and_require_a_contiguous_result_path() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let source = r#"
    test %r8d,%r8d
    jnz rest
    cmpl $0,(%rdi)
    je empty
    mov $-7,%eax
    mov %ecx,%edx
    jne save
    jmp rest
empty:
    xor %eax,%eax
save:
    movl $42,20(%rdi)
    movups %xmm0,4(%rdi)
    mov %esi,0(%rdi)
    ret
"#;
    let m = with_irreducible_tail(&scratch, source);
    let output = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    assert!(
        output
            .code
            .contains("_result_i32_neg7: if (!nv_begin_step(f, ")
    );
    assert!(output.code.contains(" if taken at 0x"));
    assert!(
        output
            .code
            .contains("_result_i32_0: if (!nv_begin_step(f, ")
    );
    assert!(output.code.contains("_writeback: if (!nv_begin_step(f, "));
    assert!(
        output
            .code
            .contains("writeback r[7]+0x0..0x17 (24 bytes, 3 stores)")
    );
    assert!(output.code.contains("field r[7]+0x4 (16 bytes)"));
    // Jump directly to every PC in the two arms and the save sequence.
    // Entering the jump with a different RAX must not install a constant.
    let mut states = m.initial_registers();
    states[0] = 0x1234_5678_9abc_def0;
    let mut cases = Vec::new();
    // Other ELF functions can contain a RET before main.
    for i in m
        .program
        .instructions()
        .iter()
        .filter(|i| i.address() >= m.program.entry())
    {
        for flag in [0, 1] {
            for budget in [1, 4, 32] {
                cases.push(Case {
                    pc: i.address(),
                    input: [flag, 2, 3, 4],
                    budget,
                    patch: None,
                });
            }
        }
        if matches!(i, module_ir::Instruction::Return { .. }) {
            break;
        }
    }
    assert_eq!(cases.len(), 13 * 2 * 3);
    assert_eq!(cases[0].pc, m.program.entry());
    let expected: Vec<_> = cases
        .iter()
        .map(|c| module_fixture::expected_with_state(&m, c, Some(&states)).0)
        .collect();
    let comparisons = module_fixture::check_generated_with_state(
        &m,
        &cases,
        &expected,
        &scratch.0,
        true,
        &[64],
        Some(&states),
    );
    assert_eq!(comparisons, 468);
    for broken in [
        source.replace("20(%rdi)", "24(%rdi)"),
        source.replace("20(%rdi)", "16(%rdi)"),
        source.replace("    ret", "    mov $9,%eax\n    ret"),
        source.replace("    movups", "    add $4,%rdi\n    movups"),
        source.replace("mov $-7,%eax", "mov $0,%eax"),
        source.replace("mov %ecx,%edx", "mov %ecx,%eax"),
    ] {
        let m = with_irreducible_tail(&scratch, &broken);
        let output = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
        assert!(output.report.goto_functions > 0);
        assert!(!output.code.contains("_writeback:"));
        assert!(!output.code.contains("_result_i32_"));
    }
}

#[test]
fn refill_roles_require_matching_reads_updates_and_stores() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    // All fields share a base and the update order differs from bzip2.
    let source = r#"
    mov 16(%rdi), %r8d
    jmp check
more:
    mov 8(%rdi), %r9d
    test %r9d,%r9d
    jz rest
    mov (%rdi), %rax
    movzbl (%rax),%edx
    add $1,%rax
    mov %rax,(%rdi)
    sub $1,%r9d
    mov %r9d,8(%rdi)
    mov 12(%rdi),%ecx
    shl $8,%ecx
    or %edx,%ecx
    mov %ecx,12(%rdi)
    add $8,%r8d
    mov %r8d,16(%rdi)
check:
    cmp $15,%r8d
    jle more
"#;
    let m = with_irreducible_tail(&scratch, source);
    let rendered = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    assert!(rendered.code.contains("nv_pending = buffered_bits"));
    assert!(rendered.code.contains("nv_pending = input_remaining"));
    let roles = [
        ("input_cursor", 0),
        ("input_byte", 2),
        ("next_cursor", 0),
        ("remaining_bytes", 9),
        ("bit_buffer", 1),
        ("shifted_buffer", 1),
        ("refilled_buffer", 1),
        ("new_bit_count", 8),
    ];
    for (name, reg) in roles {
        assert_eq!(
            rendered
                .code
                .matches(&format!("    {name} = r[{reg}] = "))
                .count(),
            1,
            "{name}"
        );
    }
    assert!(rendered.code.contains("nv_add64(r, input_cursor, 1)"));
    assert!(
        rendered
            .code
            .contains("nv_or32(r, (uint32_t)shifted_buffer, (uint32_t)input_byte)")
    );
    assert!(rendered.code.contains("nirvana_load(&m, input_cursor, 1)"));
    let data = module_fixture::state_address(&m) + 24;
    let mut cases: Vec<_> = [0, 1, 2]
        .into_iter()
        .flat_map(|remaining| {
            [3, 6, 14, 17, 31, 128].map(|budget| Case {
                pc: m.program.entry(),
                input: [data, remaining, 0, 0x1234],
                budget,
                patch: None,
            })
        })
        .collect();
    // Exercise direct reentry at every step of the update with register
    // values that need not come from a preceding load or iteration.
    for i in m
        .program
        .instructions()
        .iter()
        .filter(|i| i.address() >= m.program.entry())
        .take(19)
    {
        for budget in [1, 3, 64] {
            cases.push(Case {
                pc: i.address(),
                input: [data, 1, 0, 0x1234],
                budget,
                patch: None,
            });
        }
    }
    let expected: Vec<_> = cases
        .iter()
        .map(|c| module_fixture::expected(&m, c).0)
        .collect();
    assert_eq!(
        module_fixture::check_generated(&m, &cases, &expected, &scratch.0, true),
        75 * 6
    );

    for broken in [
        source.replace("shl $8", "shl $4"),
        source.replace("12(%rdi)", "14(%rdi)"),
        source.replace("add $1,%rax", "add $2,%rax"),
        source.replace("mov %r9d,8", "mov %r9d,20"),
        source.replace("mov 16(%rdi)", "mov 20(%rdi)"),
    ] {
        let m = with_irreducible_tail(&scratch, &broken);
        let c = nirvana::module_readable::emit_c_with_locals(&m)
            .unwrap()
            .code;
        assert!(c.contains("nv_pending = ") && c.contains("for (;;) {"));
        assert!(!c.contains("buffered_bits") && !c.contains("input_remaining"));
        assert!(roles.iter().all(|(name, _)| !c.contains(name)));
    }
}

#[test]
fn irreducible_function_uses_one_local_goto_body_and_safe_symbol_names() {
    let scratch = native::Scratch::new();
    let module = with_irreducible_tail(
        &scratch,
        r#"
    mov $3,%ecx
    jmp loop_test
loop_body:
    sub $1,%ecx
loop_test:
    test %ecx,%ecx
    jnz loop_body
    movabs $0x112233448000005a,%rax
    cmp $7,%eax
    jle letter
    inc %edx
letter:
    cmp $90,%al
    je unsigned_word
    inc %edx
unsigned_word:
    cmp $7,%ax
    ja nonadjacent
    inc %edx
nonadjacent:
    cmp $3,%eax
    mov $3,%eax
    jne rest
    inc %edx
"#,
    );
    let output = compare(&module, &scratch);
    assert!(output.report.goto_functions >= 1);
    // A backward body and a forward test form a natural loop before
    // two irreducible regions. Preserve every jump PC, including the empty
    // jump to the test, and check resumption *inside* the recovered loop.
    let named = nirvana::module_readable::emit_c_with_locals(&module).unwrap();
    for rendered in [&output, &named] {
        let body = rendered
            .code
            .split("/* goto fallback:")
            .nth(1)
            .unwrap()
            .split("nv_resume: ;")
            .next()
            .unwrap();
        assert_eq!(body.matches("for (;;) {").count(), 1);
        assert!(body.contains("break;"));
        assert!(body.contains("nv_test32(r, "));
        assert!(body.contains("nv_pending = nirvana_signed32("));
        assert!(body.contains("nv_pending = (uint8_t)") && body.contains(" != 'Z';"));
        assert!(body.matches("if (nv_pending) {\n").count() >= 3);
        assert!(body.contains("nv_pending = (uint16_t)"));
        // The intervening MOV preserves flags while replacing the operand.
        assert_eq!(body.matches("nv_cmp32(r, ").count(), 1);
        assert!(body.contains("goto nv_step_"));
        assert!(!body.contains("goto nv_step_1;"));
    }
    use crate::support::module_fixture::{self, Case};
    let mut cases = Vec::new();
    for instruction in module.program.instructions() {
        for budget in [0, 1, 2, 7, 64] {
            cases.push(Case {
                pc: instruction.address(),
                input: [0; 4],
                budget,
                patch: None,
            });
        }
    }
    let rows: Vec<_> = cases
        .iter()
        .map(|c| module_fixture::expected(&module, c).0)
        .collect();
    module_fixture::check_generated(&module, &cases, &rows, &scratch.0, true);
    // Direct entry at a Jcc may carry flags unrelated to the operands,
    // including non-boolean words. XOR with 1 is then not logical negation.
    let mut regs = module.initial_registers();
    regs[0] = 0x8000_005a;
    regs[16..20].copy_from_slice(&[2, 3, 4, 5]);
    let rows: Vec<_> = cases
        .iter()
        .map(|c| module_fixture::expected_with_state(&module, c, Some(&regs)).0)
        .collect();
    module_fixture::check_generated_with_state(
        &module,
        &cases,
        &rows,
        &scratch.0,
        true,
        &[64],
        Some(&regs),
    );
    assert!(output.code.contains("goto fallback"));
    assert!(!output.code.contains("function*/??/name"));
    assert!(!output.code.contains("??/"));
}

#[test]
fn chained_loop_preserves_each_interior_entry_and_budget() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let m = with_irreducible_tail(
        &scratch,
        r#"
    mov $3,%ecx
    jmp .Lcount
.Lafter:
    addl $7,16(%rdi)
    jmp rest
.Lcount:
    sub $1,%ecx
    jnz .Lcount
    jmp .Lafter
"#,
    );
    let pcs = m
        .program
        .instructions()
        .iter()
        .map(|i| i.address())
        .filter(|&pc| pc >= m.program.entry())
        .take(8)
        .collect::<Vec<_>>();
    assert_eq!(pcs.len(), 8);
    for output in [
        nirvana::module_readable::emit_c(&m).unwrap(),
        nirvana::module_readable::emit_c_with_locals(&m).unwrap(),
    ] {
        let mut body = output.code.as_str();
        for n in [0, 1, 4, 5, 6, 2, 3, 7] {
            let (before, after) = body
                .split_once(&format!("nv_begin_step(f, {:#x})", pcs[n]))
                .unwrap();
            if n != 0 {
                assert!(!before.contains("goto nv_step_"), "{before}");
            }
            body = after;
        }
    }
    let mut regs = m.initial_registers();
    regs[1] = 2;
    regs[16..20].copy_from_slice(&[1, 0, 1, 0]);
    let mut cases = vec![];
    let mut expected = vec![];
    for &pc in &pcs[..7] {
        for value in [0, 1, u32::MAX as u64] {
            for budget in [0, 1, 2, 3, 5, 7, 11, 64] {
                let c = Case {
                    pc,
                    input: [value, 1, value, 0],
                    budget,
                    patch: None,
                };
                let (row, _) = module_fixture::expected_with_state(&m, &c, Some(&regs));
                cases.push(c);
                expected.push(row);
            }
        }
    }
    assert_eq!(
        module_fixture::check_generated_with_state(
            &m,
            &cases,
            &expected,
            &scratch.0,
            true,
            &[64],
            Some(&regs)
        ),
        168 * 6
    );
}

#[test]
fn forward_skips_form_nested_if_arms_with_independent_resume_points() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let m = with_irreducible_tail(
        &scratch,
        r#"
    mov (%rdi),%eax
    cmp $3,%eax
    ja done_skip
    cmp $1,%eax
    jne more
    movl $5,8(%rdi)
more:
    addl $1,16(%rdi)
done_skip:
    testq $4,(%rdi)
    jne shared
    testq $2,(%rdi)
    je rest
shared:
    addl $7,24(%rdi)
"#,
    );
    let pcs = m
        .program
        .instructions()
        .iter()
        .map(|i| i.address())
        .filter(|&pc| pc >= m.program.entry())
        .take(13)
        .collect::<Vec<_>>();
    for output in [
        nirvana::module_readable::emit_c(&m).unwrap(),
        nirvana::module_readable::emit_c_with_locals(&m).unwrap(),
    ] {
        let at = |n: usize| {
            output
                .code
                .split_once(&format!("nv_begin_step(f, {:#x})", pcs[n]))
                .unwrap()
                .1
        };
        let nested = at(0)
            .split_once(&format!("nv_begin_step(f, {:#x})", pcs[7]))
            .unwrap()
            .0;
        assert_eq!(nested.matches("if (nv_pending) {\n").count(), 2);
        assert!(nested.contains(" <= 3;") && nested.contains(" == 1;"));
        assert!(!nested.contains("goto nv_step_"));
        // The other incoming edge to shared precludes treating that block
        // as a private arm of the immediately preceding JE.
        assert!(at(10).lines().take(4).any(|l| l.contains("goto nv_step_")));
    }
    let mut regs = m.initial_registers();
    regs[0] = 1;
    regs[16..20].copy_from_slice(&[2, 3, 4, 5]);
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    for &pc in &pcs[..12] {
        for value in [0, 1, 2, 3, 4, u32::MAX as u64] {
            for budget in [0, 1, 3, 7, 64] {
                let c = Case {
                    pc,
                    input: [value, 0, 0, 0],
                    budget,
                    patch: None,
                };
                let (row, _) = module_fixture::expected_with_state(&m, &c, Some(&regs));
                if pc == pcs[0] && budget == 64 {
                    assert_eq!(row[2], if value == 1 { 5 } else { 0 });
                    assert_eq!(row[3], u64::from(value <= 3));
                    assert_eq!(row[4], if value & 6 != 0 { 7 } else { 0 });
                }
                cases.push(c);
                expected.push(row);
            }
        }
    }
    assert_eq!(
        module_fixture::check_generated_with_state(
            &m,
            &cases,
            &expected,
            &scratch.0,
            true,
            &[64],
            Some(&regs)
        ),
        360 * 6
    );
}

#[test]
fn depth_yield_has_no_guest_effects_and_new_runs_clear_stale_status() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        &format!(
            ".text\n.globl main\n.type main,@function\nmain:\n{}mov $19,%eax\nret\n.size main,.-main",
            "mov $7,%eax\n".repeat(600)
        ),
    );
    let plain = nirvana::module_readable::emit_c(&module).unwrap();
    let locals = nirvana::module_readable::emit_c_with_locals(&module).unwrap();
    assert_eq!(locals.report.local_functions, locals.report.functions);
    assert_eq!(locals.report.local_fallback_functions, 0);
    assert!(
        locals.report.local_variables < 8,
        "600 unrelated dead writes should reuse a small set of locals"
    );
    let plan = nirvana::module_outline::recover(&module.program).unwrap();
    let name = &plan
        .functions
        .iter()
        .find(|f| f.function.address == module.program.entry())
        .unwrap()
        .c_name;
    let second_pc = module
        .program
        .instructions()
        .iter()
        .find(|i| i.address() > module.program.entry())
        .unwrap()
        .address();
    for (output, limit) in [
        (&plain, "NV_HOST_DEPTH_LIMIT"),
        (&locals, "NV_EFFECTIVE_HOST_DEPTH"),
    ] {
        let code = harness(
            &output.code,
            &format!(
                r#"
    struct nv_module *s=nv_create(); assert(s);
    struct nv_frame frame={{s,{limit},0}};
    uint64_t before_registers[80]; memcpy(before_registers,s->r,sizeof(before_registers));
    uint8_t *before_memory=malloc((size_t)s->size); assert(before_memory);
    memcpy(before_memory,s->memory,(size_t)s->size);
    uint64_t before_pc=s->pc,before_instructions=s->instructions_left,before_imports=s->imports_left;
    {name}(&frame);
    assert(frame.depth=={limit} && frame.yielded==1);
    assert(s->pc==before_pc && s->instructions_left==before_instructions && s->imports_left==before_imports);
    assert(s->started==0 && s->status==0);
    assert(memcmp(before_registers,s->r,sizeof(before_registers))==0);
    assert(memcmp(before_memory,s->memory,(size_t)s->size)==0);
    frame.depth={limit}-1; frame.yielded=0; s->instructions_left=0;
    {name}(&frame);
    assert(frame.depth=={limit}-1 && !frame.yielded);
    assert(s->pc==before_pc && s->status==4 && s->started==0);
    assert(memcmp(before_registers,s->r,sizeof(before_registers))==0);
    assert(memcmp(before_memory,s->memory,(size_t)s->size)==0);
    s->status=0; s->instructions_left=1;
    {name}(&frame);
    assert(frame.depth=={limit}-1 && !frame.yielded);
    assert(s->pc=={second_pc} && s->status==4 && s->started==1 && s->r[0]==7);
    assert(s->instructions_left==0 && s->imports_left==before_imports);
    s->instructions_left=before_instructions-1;
    assert(nv_run(s)==0 && s->r[0]==19 && s->started==602);
    free(before_memory); free(s->memory); free(s);
"#
            ),
        );
        for opt in ["-O0", "-O2"] {
            for depth in [1, 2, 64, 256] {
                let actual = run(&compile(&scratch, &code, opt, depth));
                assert!(
                    actual.status.success(),
                    "{}",
                    String::from_utf8_lossy(&actual.stderr)
                );
            }
        }
        for depth in [0, 257] {
            let source = scratch.0.join("invalid-depth.c");
            std::fs::write(&source, &output.code).unwrap();
            let compiled = native::compile_output(
                Command::new("cc")
                    .args(["-std=c11", "-c"])
                    .arg(format!("-DNV_HOST_DEPTH_LIMIT={depth}"))
                    .arg(source)
                    .arg("-o")
                    .arg(scratch.0.join("invalid-depth.o")),
            );
            assert!(!compiled.status.success());
            assert!(
                String::from_utf8_lossy(&compiled.stderr)
                    .contains("NV_HOST_DEPTH_LIMIT_must_be_between_1_and_256")
            );
        }
    }
}

#[test]
fn plt_import_specialization_keeps_a_runtime_target_guard() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    lea message(%rip),%rdi
    call puts@PLT
    xor %eax,%eax
    ret
.size main,.-main
.section .rodata
message: .asciz "named import"
"#,
    );
    let output = nirvana::module_readable::emit_c(&module).unwrap();
    let plan = nirvana::module_outline::recover(&module.program).unwrap();
    let puts = plan
        .imports
        .iter()
        .find(|i| i.import.name == "puts")
        .unwrap();
    assert!(output.report.import_calls >= 1);
    assert!(output.code.contains(&format!(
        "if(nv_target==UINT64_C({})) {}(f);",
        puts.import.address, puts.c_name
    )));
    for opt in ["-O0", "-O2"] {
        let actual = run(&compile(&scratch, &output.code, opt, 1));
        assert!(
            actual.status.success(),
            "{}",
            String::from_utf8_lossy(&actual.stderr)
        );
        assert_eq!(actual.stdout, b"named import\n");
    }
}

#[test]
fn arithmetic_helpers_preserve_scratch_reentry_and_both_fault_boundaries() {
    use crate::support::module_fixture::{self, Case};
    use nirvana::ir::AccessKind;
    let scratch = native::Scratch::new();
    let assembly = irreducible(
        r#"
    mov (%rdi),%rax
    mov 8(%rdi),%rcx
    add $1,%eax
    adc %rax,%rdx
    sub $1,%edx
    sbb %rdx,%rdx
    xor %rax,%r9
    and $-2,%r9
    or %edx,%r8d
    shl %cl,%r8d
    shr %cl,%rdx
    sar $3,%eax
    mov 16(%rdi),%rsi
    addl $1,4(%rsi)
    xorl %ecx,8(%rsi)
    shrq $1,16(%rsi)
    mov 8(%rsi),%rax
    jmp rest
    .pushsection .far,"a",@progbits
    .quad 0x89abcdef01234567
    .popsection
"#,
    );
    let mut m = module_with_flags(
        &scratch,
        &assembly,
        &["-Wl,--section-start=.far=0x13370000"],
    );
    assert!(m.image.memory_layout.is_some());
    let generated = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    let body = generated.code.split_once("/* function main at ").unwrap().1;
    let prefix = body.split_once("nv_resume: ;").unwrap().0;
    for operation in [
        "adc64",
        "sbb64",
        "shl32",
        "shr64",
        "sar32",
        "add_mem32",
        "xor_mem32",
        "shr_mem64",
    ] {
        assert!(
            prefix.contains(&format!("nv_{operation}(r, ")),
            "{operation}"
        );
    }
    let mut initial = m.initial_registers();
    initial[0] = u64::MAX;
    initial[1] = 64;
    initial[2] = u64::MAX;
    initial[6] = module_fixture::state_address(&m);
    initial[8] = 0x0123_4567_89ab_cdef;
    initial[16..27].copy_from_slice(&[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]);
    let pcs = m
        .program
        .instructions()
        .iter()
        .filter(|i| i.address() >= m.program.entry())
        .take(18)
        .map(|i| i.address())
        .collect::<Vec<_>>();
    let mut cases = Vec::new();
    for &pc in &pcs {
        for budget in [0, 1, 2, 64] {
            cases.push(Case {
                pc,
                input: [u64::MAX, 63, initial[6], 42],
                budget,
                patch: None,
            });
        }
    }
    // Zero-count shifts must preserve all incoming flags. Also hit the
    // boundaries of the 32- and 64-bit count masks on the sequential path.
    for count in [0, 1, 31, 32, 63, 64, 255] {
        for budget in [10, 11, 64] {
            cases.push(Case {
                pc: pcs[0],
                input: [0x7fff_ffff, count, initial[6], 0],
                budget,
                patch: None,
            });
        }
    }
    for (address, access) in [
        (u64::MAX - 4, AccessKind::Read),
        (0x13370000, AccessKind::Write),
    ] {
        let case = Case {
            pc: pcs[0],
            input: [u64::MAX, 32, address, 0],
            budget: 64,
            patch: None,
        };
        let (_, status) = module_fixture::expected_with_state(&m, &case, Some(&initial));
        assert!(
            matches!(status, Status::Fault(f) if f.access == access && f.address == address + 4)
        );
        cases.push(case);
    }
    let rows = cases
        .iter()
        .map(|c| module_fixture::expected_with_state(&m, c, Some(&initial)).0)
        .collect::<Vec<_>>();
    let comparisons = module_fixture::check_generated_with_state(
        &m,
        &cases,
        &rows,
        &scratch.0,
        true,
        &[64],
        Some(&initial),
    );
    assert_eq!(comparisons, 95 * 6);
    // The image is not the executable IR. Changing only its bytes must
    // disqualify this producer, even if it still decodes as arithmetic.
    let offset = m.image.memory_offset(pcs[11], 3).unwrap();
    m.image.memory[offset + 2] = 2;
    let changed = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    assert!(!changed.code.contains("nv_sar32("));
}

#[test]
fn straight_copies_capture_sources_before_checked_stores() {
    use crate::support::module_fixture::{self, Case};
    use nirvana::ir::AccessKind;
    let scratch = native::Scratch::new();
    let assembly = irreducible(
        r#"
    mov (%rdi),%r9
    mov 8(%rdi),%rax
    mov %eax,%ecx
    movslq %ecx,%rdx
    lea -4(%r9),%rsi
    movzwl 4(%rsi),%r8d
    mov %cx,6(%rsi)
    mov %edx,8(%rsi)
    movq $-1,12(%rsi)
    mov 4(%rsi),%rax
    jmp rest
    .pushsection .far,"a",@progbits
    .quad 0x89abcdef01234567
    .popsection
"#,
    );
    let m = module_with_flags(
        &scratch,
        &assembly,
        &["-Wl,--section-start=.far=0x13370000"],
    );
    let pc = m.program.entry();
    let data = module_fixture::state_address(&m) + 8;
    let mut regs = m.initial_registers();
    regs[0] = 0x1234_5678_8000_8001;
    regs[1] = 0xa987_6543_ffff_eedd;
    regs[6] = data - 4;
    regs[9] = data;
    regs[21] = 0xbaad_f00d;
    let rendered = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    let body = rendered
        .code
        .split_once("/* function main at ")
        .unwrap()
        .1
        .split_once("nv_resume: ;")
        .unwrap()
        .0;
    assert!(body.contains("r[9] = r[21] = nirvana_load("));
    assert!(body.contains(" + 6, 2, r[21] = (uint16_t)"));
    let case = |pc, address, budget| Case {
        pc,
        input: [address, 0x1234_5678_8000_8001, 0, 19],
        budget,
        patch: None,
    };
    let mut cases = Vec::new();
    for i in m
        .program
        .instructions()
        .iter()
        .filter(|i| i.address() >= pc)
        .take(11)
    {
        for budget in [0, 1, 2, 64] {
            cases.push(case(i.address(), data, budget));
        }
    }
    for (address, access, saved) in [
        (0x13370000, AccessKind::Write, 0x8001),
        (u64::MAX, AccessKind::Read, 0x8000_8001),
    ] {
        let c = case(pc, address, 64);
        let (row, status) = module_fixture::expected_with_state(&m, &c, Some(&regs));
        assert!(matches!(status, Status::Fault(f) if f.access == access && f.width == 2));
        assert_eq!(row[13 + 21], saved);
        cases.push(c);
    }
    let rows = cases
        .iter()
        .map(|c| module_fixture::expected_with_state(&m, c, Some(&regs)).0)
        .collect::<Vec<_>>();
    let total = module_fixture::check_generated_with_state(
        &m,
        &cases,
        &rows,
        &scratch.0,
        true,
        &[64],
        Some(&regs),
    );
    assert_eq!(total, 46 * 6);
}

#[test]
fn guarded_entry_between_a_store_and_its_branch_uses_guest_flags() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let mut m = with_irreducible_tail(
        &scratch,
        r#"
    mov (%rdi),%rax
    and $1,%eax
    testq $2,(%rdi)
    jne producer
    lea table(%rip),%rdx
    notrack jmp *(%rdx,%rax,8)
producer:
    addl $1,16(%rdi)
gap:
    movl $5,24(%rdi)
branch:
    je taken
    movl $11,8(%rdi)
    jmp rest
taken:
    movl $22,8(%rdi)
    jmp rest
.pushsection .data
.align 8
table:
    .quad producer,taken
.popsection
"#,
    );
    // Initial discovery requires a defined ZF at a table root. An open
    // hint for a mutable slot can also identify an existing interior PC.
    let table = &mut m.jump_tables[0];
    let producer = table.entries[0].target;
    let targets: Vec<_> = m
        .program
        .instructions()
        .iter()
        .map(|i| i.address())
        .filter(|&pc| pc > producer)
        .take(2)
        .collect();
    let slots = [table.entries[0].address, table.entries[1].address];
    for (&address, &target) in slots.iter().zip(&targets) {
        table
            .entries
            .push(nirvana::jump_tables::Entry { address, target });
    }
    let plain = nirvana::module_readable::emit_c(&m).unwrap();
    assert!(plain.report.goto_functions > 0);
    assert_eq!(plain.report.guarded_tail_cases, 4);
    assert!(!plain.code.contains("zero test at"));
    let mut cases = Vec::new();
    let mut rows = Vec::new();
    for selector in 0..4 {
        for low in [0, u32::MAX as u64] {
            for budget in [5, 6, 7, 64] {
                let c = Case {
                    pc: m.program.entry(),
                    input: [selector, 0, low, 0],
                    budget,
                    patch: (selector < 2).then(|| {
                        let index = selector as usize;
                        (slots[index], targets[index], 8)
                    }),
                };
                let (row, _) = module_fixture::expected(&m, &c);
                if budget == 64 {
                    assert_eq!(row[2], if selector < 2 || low != 0 { 22 } else { 11 });
                    assert_eq!(row[4], if selector == 1 { 0 } else { 5 });
                }
                cases.push(c);
                rows.push(row);
            }
        }
    }
    let total = module_fixture::check_generated_with_state(
        &m,
        &cases,
        &rows,
        &scratch.0,
        true,
        &[64],
        None,
    );
    assert_eq!(total, 32 * 6);
}

#[test]
fn stored_zero_test_uses_the_producer_even_after_aliasing_writes() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let source = r#"
    addl $1,(%rdi)
    movl $7,(%rdi)
    movl $0,4(%rdi)
    je wrapped
    movl $11,8(%rdi)
    jmp rest
wrapped:
    movl $22,8(%rdi)
    jmp rest
"#;
    let m = with_irreducible_tail(&scratch, source);
    let pcs = m
        .program
        .instructions()
        .iter()
        .filter(|i| i.address() >= m.program.entry())
        .take(4)
        .map(|i| i.address())
        .collect::<Vec<_>>();
    let c = nirvana::module_readable::emit_c_with_locals(&m)
        .unwrap()
        .code;
    assert!(c.contains(&format!("/* zero test at {:#x} */", pcs[3])));
    assert!(c.contains("nv_pending = updated_word != 0;"));
    let mut regs = m.initial_registers();
    // On interior entry, even a noncanonical ZF is used by the raw Jcc.
    regs[17] = 4;
    let mut cases = Vec::new();
    let mut rows = Vec::new();
    for &pc in &pcs {
        for low in [0, u32::MAX as u64] {
            for budget in [0, 1, 2, 3, 64] {
                let c = Case {
                    pc,
                    input: [low, 0, 0, 0],
                    budget,
                    patch: None,
                };
                let (row, _) = module_fixture::expected_with_state(&m, &c, Some(&regs));
                if budget == 64 {
                    assert_eq!(row[2], if pc == pcs[0] && low == 0 { 11 } else { 22 });
                }
                cases.push(c);
                rows.push(row);
            }
        }
    }
    let total = module_fixture::check_generated_with_state(
        &m,
        &cases,
        &rows,
        &scratch.0,
        true,
        &[64],
        Some(&regs),
    );
    assert_eq!(total, 40 * 6);
    // A different flag producer or an invalidating shift must stop recovery.
    for broken in [
        source.replace("movl $7,(%rdi)", "add $1,%ecx"),
        source.replace("addl $1,(%rdi)", "test %edi,%edi\n    shll %cl,(%rdi)"),
        source.replace("je wrapped", "jb wrapped"),
    ] {
        let m = with_irreducible_tail(&scratch, &broken);
        let c = nirvana::module_readable::emit_c_with_locals(&m)
            .unwrap()
            .code;
        assert!(!c.contains("/* zero test at "));
    }
}

#[test]
fn out_of_line_arm_keeps_private_steps_and_the_shared_continuation_distinct() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let m = with_irreducible_tail(
        &scratch,
        r#"
    mov (%rdi),%eax
    cmp $3,%eax
    ja .Lextra
    addl $1,8(%rdi)
.Lboth:
    addl $2,16(%rdi)
    jmp rest
.Lextra:
    movl $5,8(%rdi)
    test $1,%eax
    jnz .Lboth
    addl $7,24(%rdi)
    jmp .Lboth
"#,
    );
    let pcs: Vec<_> = m
        .program
        .instructions()
        .iter()
        .map(|i| i.address())
        .filter(|&pc| pc >= m.program.entry())
        .take(12)
        .collect();
    for output in [
        nirvana::module_readable::emit_c(&m).unwrap(),
        nirvana::module_readable::emit_c_with_locals(&m).unwrap(),
    ] {
        let mut body = output.code.as_str();
        for n in [0, 1, 2, 6, 7, 8, 9, 10, 3, 4, 5, 11] {
            let marker = format!("nv_begin_step(f, {:#x})", pcs[n]);
            assert_eq!(output.code.matches(&marker).count(), 1);
            let (before, after) = body.split_once(&marker).unwrap();
            if n == 6 {
                assert!(before.contains("if (nv_pending) {\n"), "{before}");
                assert!(!before.contains("goto nv_step_"), "{before}");
            } else if n == 3 {
                assert!(
                    before.contains("goto nv_step_") && before.contains("\n    }"),
                    "{before}"
                );
            }
            body = after;
        }
    }
    let mut regs = m.initial_registers();
    regs[0] = 5;
    regs[16..20].copy_from_slice(&[1, 0, 1, 0]);
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    for &pc in &pcs[..11] {
        for value in [0, 3, 4, 5, u32::MAX as u64] {
            for budget in [0, 1, 2, 5, 8, 64] {
                let c = Case {
                    pc,
                    input: [value, 0, 0, 0],
                    budget,
                    patch: None,
                };
                let (row, _) = module_fixture::expected_with_state(&m, &c, Some(&regs));
                if pc == pcs[0] && budget == 64 {
                    assert_eq!(row[2], if value > 3 { 5 } else { 1 });
                    assert_eq!(row[3], 2);
                    assert_eq!(row[4], if value > 3 && value & 1 == 0 { 7 } else { 0 });
                }
                cases.push(c);
                expected.push(row);
            }
        }
    }
    assert_eq!(
        module_fixture::check_generated_with_state(
            &m,
            &cases,
            &expected,
            &scratch.0,
            true,
            &[64],
            Some(&regs)
        ),
        330 * 6
    );
}

#[test]
fn register_guards_compare_only_the_selected_lanes_and_resume_at_raw_flags() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let m = with_irreducible_tail(
        &scratch,
        r#"
    mov (%rdi),%rax
    mov 8(%rdi),%rdx
    cmp %edx,%eax
    jle .Lsmall
    addl $1,16(%rdi)
.Lsmall:
    test %eax,%eax
    jg .Lpositive
    addl $2,16(%rdi)
.Lpositive:
    cmp %dx,%ax
    jb .Llow
    addl $4,16(%rdi)
.Llow:
    cmp %dl,%al
    jge .Lbyte
    addl $8,16(%rdi)
.Lbyte:
    cmp %rdx,%rax
    jne rest
    addl $16,16(%rdi)
"#,
    );
    let plain = nirvana::module_readable::emit_c(&m).unwrap().code;
    for text in [
        "nirvana_signed32(r[0]) > nirvana_signed32(r[2])",
        "nirvana_signed32(r[0]) <= 0",
        "(uint16_t)r[0] >= (uint16_t)r[2]",
        "nirvana_signed8(r[0]) < nirvana_signed8(r[2])",
        "nv_pending = r[0] == r[2];",
    ] {
        assert!(plain.contains(text), "{text}");
    }
    let mut regs = m.initial_registers();
    regs[0] = 0xffff_ffff_8000_0081;
    regs[2] = 0x2345_6789_7fff_0080;
    regs[16..21].copy_from_slice(&[2, 3, 4, 5, 6]);
    let pcs: Vec<_> = m
        .program
        .instructions()
        .iter()
        .map(|i| i.address())
        .filter(|&pc| pc >= m.program.entry())
        .take(17)
        .collect();
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    for &pc in &pcs {
        for (x, y) in [
            (0u64, 0u64),
            (u64::MAX, 0),
            (0, 0xffff_ffff_0000_0000),
            (0x8765_abcd_8000_0081, 0xffff_eeee_7fff_ff7f),
            (0x7fff_007f, 0x8000_0080),
            (0x1234_5678_0000_ffff, 0x7777_ffff_0000_ffff),
        ] {
            for budget in [0, 1, 2, 64] {
                let c = Case {
                    pc,
                    input: [x, y, 0, 0],
                    budget,
                    patch: None,
                };
                let (row, _) = module_fixture::expected_with_state(&m, &c, Some(&regs));
                if pc == pcs[0] && budget == 64 {
                    let flags = u64::from(x as i32 > y as i32)
                        + 2 * u64::from(x as i32 <= 0)
                        + 4 * u64::from(x as u16 >= y as u16)
                        + 8 * u64::from((x as i8) < y as i8)
                        + 16 * u64::from(x == y);
                    assert_eq!(row[3], flags);
                }
                cases.push(c);
                expected.push(row);
            }
        }
    }
    assert_eq!(
        module_fixture::check_generated_with_state(
            &m,
            &cases,
            &expected,
            &scratch.0,
            true,
            &[64],
            Some(&regs)
        ),
        408 * 6
    );
}

#[test]
fn indirect_refill_reads_the_current_stream_and_tracks_a_right_hand_bit_count() {
    use crate::support::module_fixture::{self, Case};
    let scratch = native::Scratch::new();
    let source = r#"
    mov $16,%r11d
    mov 12(%rdi),%r8d
    jmp check
more:
    mov (%rdi),%r10
    mov 8(%r10),%r9d
    test %r9d,%r9d
    jz rest
    mov (%r10),%rax
    movzbl (%rax),%edx
    add $1,%rax
    mov %rax,(%r10)
    sub $1,%r9d
    mov %r9d,8(%r10)
    mov 8(%rdi),%ecx
    shl $8,%ecx
    or %edx,%ecx
    mov %ecx,8(%rdi)
    add $8,%r8d
    mov %r8d,12(%rdi)
check:
    cmp %r8d,%r11d
    jg more
"#;
    let m = with_irreducible_tail(&scratch, source);
    let c = nirvana::module_readable::emit_c_with_locals(&m)
        .unwrap()
        .code;
    for text in [
        "input_stream = r[10] = r[21] = nirvana_load(",
        "nirvana_load(&m, input_stream + 8, 4)",
        " <= buffered_bits;",
        "nv_pending = input_remaining == 0;",
        "input_cursor = r[0] = r[21] = nirvana_load(",
    ] {
        assert!(c.contains(text), "{text}");
    }
    let state = module_fixture::state_address(&m);
    let mut cases = Vec::new();
    let mut rows = Vec::new();
    for i in m
        .program
        .instructions()
        .iter()
        .filter(|i| i.address() >= m.program.entry())
        .take(21)
    {
        for input in [
            [state + 16, 0, state + 28, 0x1234_0000_0002],
            [state + 16, 0, u64::MAX, 1],
            [state + 16, 0, 0, 0],
            [state, 1, state + 28, 2], // stream aliases its pointer and the buffer
            [state + 16, 0x8000_0000_0000_0000, state + 28, 1],
        ] {
            for budget in [1, 5, 64] {
                let case = Case {
                    pc: i.address(),
                    input,
                    budget,
                    patch: None,
                };
                let (row, _) = module_fixture::expected(&m, &case);
                if case.pc == m.program.entry() && budget == 64 && input[3] == 0x1234_0000_0002 {
                    assert_eq!(row[2], (16u64 << 32) | 0x3412);
                    assert_eq!(row[3], state + 30);
                    assert_eq!(row[4], 0x1234_0000_0000);
                }
                cases.push(case);
                rows.push(row);
            }
        }
    }
    assert_eq!(
        module_fixture::check_generated(&m, &cases, &rows, &scratch.0, true),
        315 * 6
    );
    for (copy, expected) in [
        ("mov %rdi,%rsi", true),
        ("mov %edi,%esi", false),
        ("mov %rdi,%rsi\n    add $1,%rdi", false),
        ("mov %rdi,%rsi\n    movd %xmm2,%esi", false),
    ] {
        let variant = source
            .replace(
                "mov 12(%rdi),%r8d",
                &format!("{copy}\n    mov 12(%rdi),%r8d"),
            )
            .replace("mov %r8d,12(%rdi)", "mov %r8d,12(%rsi)")
            .replace("mov 8(%rdi),%ecx", "mov 8(%rsi),%ecx")
            .replace("mov %ecx,8(%rdi)", "mov %ecx,8(%rsi)")
            .replace("mov (%rdi),%r10", "mov (%rsi),%r10");
        let m = with_irreducible_tail(&scratch, &variant);
        let c = nirvana::module_readable::emit_c_with_locals(&m)
            .unwrap()
            .code;
        assert_eq!(c.contains(" via r[7] (copy "), expected, "{copy}");
        assert_eq!(c.contains("buffered_bits"), expected, "{copy}");
    }
    for broken in [
        source.replace("mov (%rdi),%r10", "mov (%rsi),%r10"),
        source.replace("mov 8(%r10),%r9d", "mov 8(%rdi),%r9d"),
        source.replace("mov %r9d,8(%r10)", "mov %r9d,16(%r10)"),
        source.replace(
            "mov 8(%rdi),%ecx",
            "mov 8(%rdi),%r11d\n    mov 8(%rdi),%ecx",
        ),
        source.replace("jg more", "jle more"),
    ] {
        let m = with_irreducible_tail(&scratch, &broken);
        let c = nirvana::module_readable::emit_c_with_locals(&m)
            .unwrap()
            .code;
        assert!(!c.contains("input_stream") && !c.contains("buffered_bits"));
    }
}
