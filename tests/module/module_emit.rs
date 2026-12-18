//! Machine-code fixtures exercise module control flow and checked C state.
//! Assembly here is only compiler input; the emitter receives decoded ELF.
use crate::support::native;

use nirvana::linked_elf::LinkedOptions;
use nirvana::module_ir::{self, Instruction, Module, Target};
use std::path::Path;
use std::process::Command;

fn module(scratch: &native::Scratch, assembly: &str) -> Module {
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
            .arg(&source)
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

fn compile(scratch: &native::Scratch, code: &str, optimization: &str) -> std::path::PathBuf {
    let source = scratch.0.join("generated.c");
    let executable = scratch.0.join(format!("generated{}", optimization));
    std::fs::write(&source, code).unwrap();
    let output = native::compile_output(
        Command::new("cc")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                optimization,
            ])
            .arg(&source)
            .arg("-o")
            .arg(&executable),
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    executable
}

fn run(executable: &Path) -> std::process::Output {
    native::run_output(executable, Some(""), std::time::Duration::from_secs(30))
}

fn harness(code: &str, body: &str) -> String {
    format!(
        "#define main nv_standalone_main\n{code}\n#undef main\n#include <assert.h>\nint main(void) {{\n{body}\nreturn 0;\n}}\n"
    )
}

fn for_optimizations(scratch: &native::Scratch, code: &str) {
    for optimization in ["-O0", "-O2"] {
        let executable = compile(scratch, code, optimization);
        let output = run(&executable);
        assert!(
            output.status.success(),
            "{optimization}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn embedded_image_preserves_every_byte_sparse_rows_and_an_incomplete_last_row() {
    let scratch = native::Scratch::new();
    let mut m = module(
        &scratch,
        ".text\n.globl main\n.type main,@function\nmain:\n    ret\n.size main,.-main",
    );
    let code = |m: &Module| nirvana::module_emit::emit_c(m).unwrap();
    assert_eq!(m.program.memory_layout(), None);
    // This test constructs a frame without executing its instructions.
    // Keep all layout bounds valid, including the stack return slot.
    let bytes = &mut m.image.memory;
    bytes.fill(0);
    bytes.resize(bytes.len().next_multiple_of(512) + 3, 0);
    let size = bytes.len();
    let zero = code(&m);
    m.image.memory[511] = 0xff;
    let sparse = code(&m);
    let sparse_bytes = m.image.memory.clone();
    assert!(sparse.contains("][16]={"));
    for (index, byte) in m.image.memory[..1536].iter_mut().enumerate() {
        *byte = index as u8;
    }
    m.image.memory[2048] = b'?';
    m.image.memory[size - 1] = 0x80;
    let dense = code(&m);
    assert!(dense.contains("][512]={"));
    assert!(dense.contains(r#"\000\001\002\003"#));
    assert!(!dense.contains("    [3]=\n"));
    let check = |source: &str, expected: &[u8]| {
        let program = harness(
            source,
            &format!(
                r#"
    struct nv_module *s=nv_create(); assert(s);
    assert(s->size=={size});
    assert(fwrite(s->memory,1,s->size,stdout)==s->size);
    free(s->memory); free(s);
"#
            ),
        );
        for opt in ["-O0", "-O2"] {
            let exe = compile(&scratch, &program, opt);
            let output = run(&exe);
            assert!(output.status.success());
            assert_eq!(output.stdout.len(), size);
            assert!(output.stdout == expected, "initial bytes changed at {opt}");
        }
    };
    check(&zero, &vec![0; size]);
    check(&sparse, &sparse_bytes);
    check(&dense, &m.image.memory);
}

#[test]
fn standalone_internal_recursion_indirect_tail_and_modified_return_slot() {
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
    cmp $120,%eax
    jne bad
    lea tail(%rip),%rax
    call *%rax
    cmp $17,%eax
    jne bad
    call altered
    mov $99,%eax
    ret
bad:
    mov $98,%eax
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
    assert_eq!(run(&scratch.0.join("original")).status.code(), Some(42));
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    assert!(code.starts_with("#define _POSIX_C_SOURCE 200809L\n"));
    assert_eq!(code.matches("static unsigned nv_run(").count(), 1);
    for optimization in ["-O0", "-O2"] {
        let executable = compile(&scratch, &code, optimization);
        let output = run(&executable);
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn instruction_budget_precedes_effects_and_ret_uses_checked_slot() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        ".text\n.globl main\n.type main,@function\nmain: mov $19,%eax\nret\n.size main,.-main",
    );
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    let ret_address = module
        .program
        .instructions()
        .iter()
        .find_map(|instruction| match instruction {
            Instruction::Return { address, .. } => Some(*address),
            _ => None,
        })
        .unwrap();
    for_optimizations(
        &scratch,
        &harness(
            &code,
            &format!(
                r#"
    struct nv_module *s=nv_create(); assert(s);
    s->r[0]=77; s->instructions_left=0;
    assert(nv_run(s)==4 && s->started==0 && s->r[0]==77);
    s->status=0; s->instructions_left=1; s->pc=UINT64_C({ret_address});
    s->r[4]=s->base+s->size-4;
    uint64_t original_sp=s->r[4];
    assert(nv_run(s)==1 && s->started==1 && s->r[4]==original_sp);
    assert(s->fault_address==original_sp && s->fault_width==8 && s->fault_access==1);
    /* Empty host ranges permit exactly the one-past address. */
    assert(nv_check(s,s->base+s->size,0,1)==s->size);
    free(s->memory); free(s);
"#
            ),
        ),
    );
}

#[test]
fn indirect_call_operand_is_read_before_guest_stack_push() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        ".text\n.globl main\n.type main,@function\nmain: call *(%rsp)\nret\n.size main,.-main",
    );
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    for_optimizations(
        &scratch,
        &harness(
            &code,
            r#"
    struct nv_module *s=nv_create(); assert(s);
    uint64_t original_sp=s->r[4];
    assert(nv_run(s)==0 && s->started==1 && s->r[4]==original_sp-8);
    assert(s->pc==UINT64_MAX);
    free(s->memory); free(s);
"#,
        ),
    );
}

#[test]
fn plt_slot_is_read_after_push_and_import_budget_precedes_adapter() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        ".text\n.globl main\n.type main,@function\nmain: call puts@PLT\nret\n.size main,.-main",
    );
    let (slot, link) = module
        .program
        .instructions()
        .iter()
        .find_map(|instruction| match instruction {
            Instruction::Transfer {
                target: Target::Plt(slot),
                link: Some(link),
                ..
            } => Some((*slot, *link)),
            _ => None,
        })
        .unwrap();
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    for_optimizations(
        &scratch,
        &harness(
            &code,
            &format!(
                r#"
    struct nv_module *s=nv_create(); assert(s);
    s->r[4]=UINT64_C({slot})+8; s->instructions_left=1;
    assert(nv_run(s)==4 && s->started==1 && s->pc==UINT64_C({link}));
    assert(s->imports_left==NV_IMPORT_LIMIT);
    free(s->memory); free(s);
    s=nv_create(); assert(s); s->imports_left=0;
    assert(nv_run(s)==5 && s->started==1 && s->imports_left==0);
    free(s->memory); free(s);
"#
            ),
        ),
    );
}

#[test]
fn vector_guards_precede_all_lane_effects_and_instruction_budget_precedes_guard() {
    for (opcode, alignment_fault) in [("movups", false), ("movaps", true)] {
        let scratch = native::Scratch::new();
        let module = module(
            &scratch,
            &format!(
                ".text\n.globl main\n.type main,@function\nmain: {opcode} (%rdi),%xmm0\nret\n.size main,.-main"
            ),
        );
        let code = nirvana::module_emit::emit_c(&module).unwrap();
        let alignment_case = if alignment_fault {
            r#"
    s->status=0; s->instructions_left=1; s->started=0; s->pc=entry;
    s->r[7]=s->base+1;
    assert(nv_run(s)==9 && s->started==1 && s->r[32]==111 && s->r[33]==222);
    assert(s->fault_width==16 && s->fault_access==1);
"#
        } else {
            ""
        };
        for_optimizations(
            &scratch,
            &harness(
                &code,
                &format!(
                    r#"
    struct nv_module *s=nv_create(); assert(s); uint64_t entry=s->pc;
    s->r[32]=111; s->r[33]=222; s->r[7]=s->base+s->size-8;
    assert(nv_run(s)==1 && s->started==1 && s->r[32]==111 && s->r[33]==222);
    assert(s->fault_width==16 && s->fault_access==1);
    s->status=0; s->instructions_left=0; s->started=0; s->pc=entry;
    s->fault_width=0;
    assert(nv_run(s)==4 && s->started==0 && s->fault_width==0);
    assert(s->r[32]==111 && s->r[33]==222);
    {alignment_case}
    free(s->memory); free(s);
"#
                ),
            ),
        );
    }
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        ".text\n.globl main\n.type main,@function\nmain: movups %xmm0,(%rdi)\nret\n.size main,.-main",
    );
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    for_optimizations(
        &scratch,
        &harness(
            &code,
            r#"
    struct nv_module *s=nv_create(); assert(s);
    s->r[7]=s->base+s->size-8; s->r[32]=111; s->r[33]=222;
    memset(s->memory+s->size-8,0x5a,8);
    assert(nv_run(s)==1 && s->started==1 && s->fault_width==16 && s->fault_access==2);
    for(unsigned i=0;i<8;++i) assert(s->memory[s->size-8+i]==0x5a);
    free(s->memory); free(s);
"#,
        ),
    );
}

#[test]
fn vector_lane_snapshots_match_interpreter_registers_and_complete_memory() {
    let scratch = native::Scratch::new();
    let mut module = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    movups (%rdi),%xmm0
    movq %rsi,%xmm1
    punpcklqdq %xmm1,%xmm0
    movups %xmm0,(%rdx)
    movd (%rdi),%xmm2
    movq %xmm0,%xmm3
    movhlps %xmm0,%xmm3
    punpckldq %xmm2,%xmm3
    movd %xmm3,%esi
    movq %xmm3,16(%rdx)
    ret
.size main,.-main
"#,
    );
    let low = 0x1122334455667788u64;
    let high = 0xaabbccddeeff0011u64;
    module.image.memory[..8].copy_from_slice(&low.to_le_bytes());
    module.image.memory[8..16].copy_from_slice(&0x9999888877776666u64.to_le_bytes());
    let mut registers = module.initial_registers();
    registers[7] = module.image.memory_base;
    registers[6] = high;
    registers[2] = module.image.memory_base + 32;
    let report = module
        .program
        .run(
            &registers,
            module.image.memory_base,
            &module.image.memory,
            module_ir::Limits::default(),
            &mut module_ir::RejectImports,
        )
        .unwrap();
    assert_eq!(report.status, module_ir::Status::Returned(0));
    assert_eq!(report.state.registers[32..36], [low, high, high, 0]);
    assert_eq!(&report.state.memory[32..40], &low.to_le_bytes());
    assert_eq!(&report.state.memory[40..48], &high.to_le_bytes());
    let packed = (high & 0xffff_ffff) | ((low & 0xffff_ffff) << 32);
    assert_eq!(report.state.registers[6], high & 0xffff_ffff);
    assert_eq!(&report.state.memory[48..56], &packed.to_le_bytes());
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    let code = harness(
        &code,
        &format!(
            r#"
    struct nv_module *s=nv_create(); assert(s);
    s->r[7]=s->base; s->r[6]=UINT64_C({high}); s->r[2]=s->base+32;
    assert(nv_run(s)==0 && s->started==UINT64_C({}));
    assert(fwrite(s->r,sizeof(s->r),1,stdout)==1);
    assert(fwrite(s->memory,(size_t)s->size,1,stdout)==1);
    free(s->memory); free(s);
"#,
            report.state.trace.len()
        ),
    );
    let expected_registers: Vec<_> = report
        .state
        .registers
        .iter()
        .flat_map(|value| value.to_le_bytes())
        .collect();
    for optimization in ["-O0", "-O2"] {
        let output = run(&compile(&scratch, &code, optimization));
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            output.stdout.len(),
            expected_registers.len() + report.state.memory.len()
        );
        assert_eq!(
            &output.stdout[..expected_registers.len()],
            expected_registers
        );
        let mismatch = output.stdout[expected_registers.len()..]
            .iter()
            .zip(&report.state.memory)
            .position(|(actual, expected)| actual != expected);
        assert_eq!(
            mismatch, None,
            "C/interpreter memory differ at offset {mismatch:?}"
        );
    }
}

#[test]
fn unusual_function_symbol_cannot_break_emitted_c_comment() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    jmp "function*/??/name"
.size main,.-main
.type "function*/??/name",@function
"function*/??/name":
    xor %eax,%eax
    ret
.size "function*/??/name",.-"function*/??/name"
"#,
    );
    let code = nirvana::module_emit::emit_c(&module).unwrap();
    assert!(!code.contains("function*/??/name"));
    for_optimizations(&scratch, &code);
}

#[test]
fn initial_ram_including_root_slot_and_errno_is_preserved_exactly() {
    let scratch = native::Scratch::new();
    let mut module = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    xor %eax,%eax
    ret
.size main,.-main
"#,
    );
    let errno = (module.program.errno_address() - module.image.memory_base) as usize;
    module.image.memory[errno..errno + 4].copy_from_slice(&0x12345678u32.to_le_bytes());
    for valid_return in [true, false] {
        if !valid_return {
            let root = (module.image.stack_pointer - 16 - module.image.memory_base) as usize;
            module.image.memory[root..root + 8].fill(0);
        }
        let report = module
            .program
            .run(
                &module.initial_registers(),
                module.image.memory_base,
                &module.image.memory,
                module_ir::Limits::default(),
                &mut module_ir::RejectImports,
            )
            .unwrap();
        assert_eq!(
            &report.state.memory[errno..errno + 4],
            &0x12345678u32.to_le_bytes()
        );
        assert_eq!(
            report.status,
            if valid_return {
                module_ir::Status::Returned(0)
            } else {
                module_ir::Status::UnknownTarget(0)
            }
        );
        let body = format!(
            r#"
    struct nv_module *s=nv_create();assert(s);
    assert(nv_read(s,s->errno_address,4)==UINT32_C(0x12345678));
    assert(nv_run(s)=={});
    assert(s->pc==UINT64_C({}));
    assert(s->r[4]==UINT64_C({}));
    assert(nv_read(s,s->errno_address,4)==UINT32_C(0x12345678));
    free(s->memory);free(s);
"#,
            if valid_return { 0 } else { 2 },
            report.pc,
            report.state.registers[4]
        );
        for_optimizations(
            &scratch,
            &harness(&nirvana::module_emit::emit_c(&module).unwrap(), &body),
        );
    }
}

#[test]
fn direct_calls_need_original_code_identity_instead_of_synthetic_import_collision() {
    let scratch = native::Scratch::new();
    let module = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    call callee
    ret
.size main,.-main
.type callee,@function
callee:
    xor %eax,%eax
    ret
.size callee,.-callee
.type unused_import,@function
unused_import:
    call puts@PLT
    ret
.size unused_import,.-unused_import
"#,
    );
    let mut bytes = std::fs::read(scratch.0.join("original")).unwrap();
    let original = &module.image.function.bytes;
    assert_eq!(original[0], 0xe8);
    let matches: Vec<_> = bytes
        .windows(original.len())
        .enumerate()
        .filter_map(|(i, word)| (word == original).then_some(i))
        .collect();
    assert_eq!(matches.len(), 1);
    let displacement = i32::try_from(
        i128::from(module.image.puts_address) - i128::from(module.image.function.address + 5),
    )
    .unwrap();
    bytes[matches[0] + 1..matches[0] + 5].copy_from_slice(&displacement.to_le_bytes());
    let error = module_ir::lift_elf(
        &bytes,
        "main",
        LinkedOptions {
            load_bias: 0,
            ..Default::default()
        },
    )
    .unwrap_err()
    .to_string();
    assert!(error.contains("unsupported direct target"), "{error}");
}

fn without_imports(scratch: &native::Scratch, body: &str) -> Module {
    let source = scratch.0.join("freestanding.S");
    let executable = scratch.0.join("guest");
    std::fs::write(
        &source,
        format!(
            concat!(
                ".text\n.globl main\n.type main,@function\nmain:\n{}\n",
                ".size main,.-main\n.section .note.GNU-stack,\"\",@progbits\n"
            ),
            body
        ),
    )
    .unwrap();
    native::compile(
        Command::new("cc")
            .args([
                "-nostdlib",
                "-no-pie",
                "-Wl,--build-id=none",
                "-Wl,-e,main",
                "-Wl,--section-start=.far=0x13370000",
            ])
            .arg(source)
            .arg("-o")
            .arg(&executable),
    );
    let m = module_ir::lift_elf(
        &std::fs::read(executable).unwrap(),
        "main",
        LinkedOptions {
            load_bias: 0,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(m.program.imports().is_empty());
    m
}

fn emit_modes(m: &Module) -> [String; 3] {
    [
        nirvana::module_emit::emit_c(m).unwrap(),
        nirvana::module_readable::emit_c(m).unwrap().code,
        nirvana::module_readable::emit_c_with_locals(m)
            .unwrap()
            .code,
    ]
}

const COPY_WORD: &str = r#"
    sub $32,%rsp
    movq $127,(%rsp)
    mov %rsp,%rsi
    lea 8(%rsp),%rdi
    mov $1,%ecx
    rep movsq
    movsbl 8(%rsp),%eax
    add $32,%rsp
    ret"#;

const SPARSE_TRAP: &str = r#"
    ud2
    .pushsection .far,"aw",@progbits
    .quad 42
    .popsection"#;

#[test]
fn module_support_follows_emitted_calls_even_without_imports() {
    let scratch = native::Scratch::new();
    for (body, copy) in [("mov $127,%eax\nret", false), (COPY_WORD, true)] {
        let m = without_imports(&scratch, body);
        for code in emit_modes(&m) {
            for absent in [
                "nv_posix_call(",
                "nv_available(",
                "nv_stos(",
                "nirvana_srem64(",
                "nirvana_sext16(",
            ] {
                assert!(!code.contains(absent), "{absent}");
            }
            assert!(code.contains("static inline uint64_t nv_read("));
            for helper in ["nv_write", "nv_movs", "nv_string_transfer"] {
                assert_eq!(
                    code.contains(&format!("static inline void {helper}(")),
                    copy,
                    "{helper}"
                );
            }
            if !copy {
                assert!(!code.contains("nirvana_load("));
            }
            let exe = compile(&scratch, &code, "-O2");
            assert_eq!(run(&exe).status.code(), Some(127));
        }
    }
}

#[test]
fn sparse_trap_needs_no_guest_memory_accessors() {
    let scratch = native::Scratch::new();
    let m = without_imports(&scratch, SPARSE_TRAP);
    assert!(m.image.memory_layout.is_some());
    for code in emit_modes(&m) {
        assert!(!code.contains("nv_check("));
        let exe = compile(&scratch, &code, "-O2");
        let output = run(&exe);
        assert_eq!(output.status.code(), Some(11));
        assert!(String::from_utf8_lossy(&output.stderr).contains("status=11 "));
    }
}

#[test]
#[ignore = "requires Clang; set NIRVANA_CLANG"]
fn clang_accepts_module_support_at_both_optimization_levels() {
    let scratch = native::Scratch::new();
    let compiler = std::env::var_os("NIRVANA_CLANG").unwrap_or_else(|| "clang".into());
    let source = scratch.0.join("generated.c");
    let exe = scratch.0.join("program");
    for (m, expected) in [
        (without_imports(&scratch, "mov $127,%eax\nret"), 127),
        (without_imports(&scratch, COPY_WORD), 127),
        (without_imports(&scratch, SPARSE_TRAP), 11),
        (
            module(
                &scratch,
                ".text\n.globl main\n.type main,@function\nmain: mov $127,%eax\nret\n.size main,.-main",
            ),
            127,
        ),
    ] {
        for code in emit_modes(&m) {
            std::fs::write(&source, code).unwrap();
            for opt in ["-O0", "-O2"] {
                native::compile(
                    Command::new(&compiler)
                        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", opt])
                        .arg(&source)
                        .arg("-o")
                        .arg(&exe),
                );
                assert_eq!(run(&exe).status.code(), Some(expected));
            }
        }
    }
}

#[test]
fn paddq_memory_checks_the_whole_access_before_writing_either_lane() {
    use crate::support::module_fixture::{
        Case, check_generated_with_memory, expected_with_state, state_address,
    };
    use nirvana::module_ir::{Limit, Status};
    let scratch = native::Scratch::new();
    let m = module(
        &scratch,
        r#"
.text
.globl main
.type main,@function
main:
    mov 24(%rdi), %rsi
    paddq (%rsi), %xmm15
    ret
.size main,.-main
"#,
    );
    let mut regs = m.initial_registers();
    regs[62] = u64::MAX;
    regs[63] = 5;
    regs[64..69].fill(0x6789);
    let state = state_address(&m);
    let source = (state + 15) & !15;
    let index = ((source - state) / 8) as usize;
    assert!(index <= 1);
    let entry = m.program.entry();
    let guard = m
        .program
        .instructions()
        .iter()
        .find(|i| matches!(i, Instruction::Vector(_)))
        .unwrap()
        .address();
    let mut cases = Vec::new();
    let mut rows = Vec::new();
    let mut memories = Vec::new();
    for address in [
        source,
        source + 1,
        m.image.memory_base + m.image.memory.len() as u64 - 8,
        u64::MAX - 7,
    ] {
        for budget in 0..=3 {
            let mut input = [0, 0, 0, address];
            input[index] = 1;
            input[index + 1] = u64::MAX;
            let case = Case {
                input,
                pc: entry,
                budget,
                patch: None,
            };
            let (row, status) = expected_with_state(&m, &case, Some(&regs));
            let (_, memory) =
                crate::support::module_fixture::prepare_with_state(&m, &case, Some(&regs));
            let add = budget >= 2 && address == source;
            if budget < 2 || add && budget == 2 {
                assert_eq!(status, Status::Suspended(Limit::Instructions));
            } else if add {
                assert!(matches!(status, Status::Returned(_)));
            } else {
                if address == source + 1 {
                    assert!(matches!(status, Status::Alignment(_)));
                } else {
                    assert!(matches!(status, Status::Fault(_)));
                }
                assert_eq!(&row[10..13], &[address, 16, 1]);
                assert_eq!(row[6], guard);
                assert_eq!(row[7], 2);
            }
            let post = &row[13..93];
            if add {
                assert_eq!(&post[62..64], &[0, 4]);
            } else {
                assert_eq!(&post[62..69], &regs[62..69]);
            }
            memories.push(memory);
            cases.push(case);
            rows.push(row);
        }
    }
    assert_eq!(
        check_generated_with_memory(&m, &cases, &rows, &memories, &scratch.0, &regs),
        cases.len() * 6
    );
}
