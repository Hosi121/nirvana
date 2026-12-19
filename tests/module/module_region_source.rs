//! Independent byte and control oracle for the pinned development ELF.
//! No Lua source or symbols beyond the chosen entry are supplied to recovery.
use crate::support::{module_fixture as fixture, native};
use nirvana::{
    ir::AccessKind,
    linked_elf::LinkedOptions,
    module_ir::{self, Limits, Module, RejectImports, Status},
};

fn lua() -> Module {
    let path = std::env::var_os("NIRVANA_LUA_ELF").expect("set NIRVANA_LUA_ELF");
    let m = module_ir::lift_elf(
        &std::fs::read(path).unwrap(),
        "genlink",
        LinkedOptions {
            load_bias: 0x10000,
            stack_size: 4096,
        },
    )
    .unwrap();
    assert_eq!(m.program.entry(), 0x25ad0);
    m
}

fn offset(tag: u8) -> Option<u64> {
    match tag {
        5 => Some(48),
        6 | 38 => Some(16),
        7 => Some(32),
        8 => Some(72),
        10 => Some(120),
        _ => None,
    }
}

#[test]
#[ignore = "requires pinned Lua 5.4.7 ELF; see docs/evaluation.md"]
fn lua_table_state_and_resume() {
    let m = lua();
    let scratch = native::Scratch::new();
    let obj = fixture::state_address(&m);
    let mut initial = m.initial_registers();
    initial[6] = obj;
    // The two argument bases coincide. The tag and flags occupy bytes 8,9.
    let case = |tag: u8, age: u8| fixture::Case {
        input: [
            0x1234,
            u64::from_le_bytes([tag, age | 0xb8, 0, 0, 0, 0, 0, 0]),
            1,
            2,
        ],
        pc: m.program.entry(),
        budget: 64,
        patch: Some((obj + 144, 0xdead_beef, 8)),
    };
    let mut counts = [0; 2];
    for tag in 0..=255 {
        for age in 0..8 {
            let (r, mut expected) =
                fixture::prepare_with_state(&m, &case(tag, age), Some(&initial));
            let report = m
                .program
                .run(
                    &r,
                    m.image.memory_base,
                    &expected,
                    Limits {
                        instructions: 64,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            let flags = m.image.memory_offset(obj + 9, 1).unwrap();
            match (age, offset(tag)) {
                (5, None) => {
                    assert!(
                        matches!(report.status,Status::Fault(f) if f.address==0 && f.access==AccessKind::Write && f.width==8)
                    );
                    counts[1] += 1;
                }
                (5, Some(field)) => {
                    let link = m.image.memory_offset(obj + field, 8).unwrap();
                    let head = m.image.memory_offset(obj + 144, 8).unwrap();
                    expected.copy_within(head..head + 8, link);
                    expected[head..head + 8].copy_from_slice(&obj.to_le_bytes());
                    expected[flags] &= 0xc7;
                    assert!(matches!(report.status, Status::Returned(_)));
                    counts[0] += 1;
                }
                _ => {
                    if age == 6 {
                        expected[flags] ^= 2;
                    }
                    assert!(matches!(report.status, Status::Returned(_)));
                    counts[0] += 1;
                }
            }
            assert!(report.state.memory == expected, "tag {tag} age {age}");
        }
    }
    println!("normal, cold fault: {counts:?}");
    assert_eq!(counts, [1798, 250]);

    let mut cases: Vec<_> = [0, 5, 6, 7, 8, 9, 10, 38, 255]
        .into_iter()
        .map(|t| case(t, 5))
        .collect();
    cases.extend((0..=26).map(|budget| fixture::Case {
        budget,
        ..case(10, 5)
    }));
    cases.extend([case(10, 6), case(10, 0)]);
    let rows: Vec<_> = cases
        .iter()
        .map(|c| fixture::expected_with_state(&m, c, Some(&initial)).0)
        .collect();
    assert_eq!(
        fixture::check_generated_with_state(
            &m,
            &cases,
            &rows,
            &scratch.0,
            true,
            &[64],
            Some(&initial)
        ),
        cases.len() * 6
    );
}

#[test]
#[ignore = "requires pinned Lua 5.4.7 ELF; see docs/evaluation.md"]
fn lua_region_projection() {
    use nirvana::{
        codegen::module_region,
        ssa::{Site, SsaFunction},
        structure::StructuredFunction,
        structure_verify::{FlowGraph, FlowNode},
    };
    let m = lua();
    let [table] = m.jump_tables.as_slice() else {
        panic!("expected one jump table")
    };
    assert_eq!(table.entry_limit_hint, Some(34));
    assert_eq!(table.entries.len(), 34);
    assert_eq!(table.targets().len(), 6);
    assert!(
        module_region::recover_slot(&m, 4)
            .unwrap_err()
            .contains("outside entry function")
    );
    for (k, slot) in table.entries.iter().enumerate() {
        assert_eq!(slot.address, 0x45b18 + 4 * k as u64);
        let expected = match k {
            0 => 0x25b35,
            1 | 33 => 0x25b20,
            2 => 0x25b3b,
            3 => 0x25b41,
            5 => 0x25b47,
            _ => 0x15b45,
        };
        assert_eq!(slot.target, expected);
    }
    let region = module_region::recover(&m).unwrap();
    let p = region.program();
    let targets = &region.guards()[&0x25b18];
    assert_eq!(targets, &[0x25b20, 0x25b35, 0x25b3b, 0x25b41, 0x25b47]);
    let ssa = SsaFunction::build(p).unwrap();
    let tree = StructuredFunction::recover(p).unwrap();
    let flow = FlowGraph::from_nodes(tree.body()).unwrap();
    for &pc in targets {
        assert!(
            flow.nodes()
                .iter()
                .any(|n| matches!(n,FlowNode::Step{address,..} if *address==pc))
        );
        assert!(
            ssa.point(Site {
                instruction: pc,
                assignment: Some(0)
            })
            .unwrap()
            .definition
            .is_some()
        );
    }
    let c = region.emit().unwrap();
    assert!(c.structure_evidence.is_some());
    assert!(c.code.contains("switch ("), "{}", c.code);
    assert_eq!(c.parameters, [nirvana::ir::Reg(6), nirvana::ir::Reg(7)]);
    let scratch = native::Scratch::new();
    let src = scratch.0.join("region.c");
    let exe = scratch.0.join("region");
    let harness = format!(
        r#"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#define SIZE {size}
#define BASE UINT64_C({base})
#define OBJ UINT64_C({obj})
static uint8_t start[SIZE], observed[SIZE], expected[SIZE];
static void put(uint64_t address, uint64_t value) {{
    for (unsigned i=0;i<8;i++) expected[address-BASE+i]=(uint8_t)(value>>(8*i));
}}
int main(void) {{
    assert(fread(start,1,SIZE,stdin)==SIZE);
    static const unsigned link[256] = {{[5]=48,[6]=16,[7]=32,[8]=72,[10]=120,[38]=16}};
    for(unsigned t=0;t<256;t++) for(unsigned a=0;a<8;a++) {{
        uint64_t ctx = OBJ + (t%2 ? 160 : 0);
        memcpy(expected,start,SIZE);
        put(ctx+144,123456);
        expected[OBJ-BASE+8]=(uint8_t)t;
        expected[OBJ-BASE+9]=(uint8_t)(a|0xb8);
        memcpy(observed,expected,SIZE);
        uint64_t pc=0x25ae3;
        if(a==6) {{
            expected[OBJ-BASE+9]^=2;
            pc=0x25aee;
        }} else if(a==5) {{
            if(!link[t]) pc=0x15b45;
            else {{
                put(OBJ+link[t],123456);
                put(ctx+144,OBJ);
                expected[OBJ-BASE+9]&=0xc7;
                pc=0x25b34;
            }}
        }}
        assert(nirvana_readable(OBJ,ctx,observed,BASE,SIZE)==pc);
        assert(!memcmp(observed,expected,SIZE));
    }}
}}
"#,
        size = m.image.memory.len(),
        base = m.image.memory_base,
        obj = fixture::state_address(&m)
    );
    std::fs::write(&src, c.code + &harness).unwrap();
    check_region(&src, &exe, &m, &[]);
}

pub(super) fn check_region(
    src: &std::path::Path,
    exe: &std::path::Path,
    m: &Module,
    link: &[&str],
) {
    compile_region(src, exe, Some(&m.image.memory), link);
}

fn compile_region(
    src: &std::path::Path,
    exe: &std::path::Path,
    input: Option<&[u8]>,
    link: &[&str],
) {
    for opt in ["-O0", "-O2"] {
        let mut flags = vec![opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"];
        flags.extend_from_slice(link);
        native::compile_c(src, exe, &flags);
        let result = native::run_output_bytes(exe, input, std::time::Duration::from_secs(5));
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

#[test]
fn region_c_tests_the_loaded_target_and_shares_the_store() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("dispatch.S");
    let binary = scratch.0.join("dispatch");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    mov (%rdi),%rax
    and $3,%eax
    lea table(%rip),%rdx
    jmp *(%rdx,%rax,8)
.Lfirst:
    lea 8(%rdi),%rcx
    jmp .Lwrite
.Lsecond:
    lea 16(%rdi),%rcx
    jmp .Lwrite
.Lthird:
    lea 24(%rdi),%rcx
.Lwrite:
    movq $123,(%rcx)
    ret
.size fixture,.-fixture
.data
.align 8
table:
    .quad .Lfirst,.Lsecond,.Lthird,.Lfirst
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let m = module_ir::lift_elf(
        &std::fs::read(binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let table = &m.jump_tables[0];
    let region = nirvana::codegen::module_region::recover(&m).unwrap();
    let c = region.emit().unwrap();
    assert_eq!(c.parameters, [nirvana::ir::Reg(7)]);
    let body = c.code.split_once("uint64_t nirvana_readable(").unwrap().1;
    assert!(body.contains("switch ("), "{body}");
    assert_eq!(body.matches("write64(").count(), 1, "{body}");
    let entry = m.program.entry();
    let ret = m
        .program
        .instructions()
        .iter()
        .find(|i| matches!(i, module_ir::Instruction::Return { .. }) && i.address() >= entry)
        .unwrap()
        .address();
    let source = scratch.0.join("dispatch.c");
    let test = scratch.0.join("check");
    let result = region.emit_result().unwrap();
    assert_eq!(result.parameters, c.parameters);
    let (located, sites) = region.emit_result_with_sites().unwrap();
    assert_eq!(result.code, located.code);
    let statement = |needle: &str| {
        let line = located
            .code
            .lines()
            .position(|l| l.trim_start().starts_with(needle))
            .unwrap()
            + 1;
        &sites[&line]
    };
    assert_eq!(
        statement("return (struct nirvana_result){.pc = UINT64_C("),
        &[ret]
    );
    let store = statement("write64(");
    assert_eq!(store.len(), 1);
    assert!(m.program.instructions().iter().any(
        |i| matches!(i, module_ir::Instruction::Core(c) if c.address==store[0] &&
            c.assignments.iter().any(|a|matches!(a.destination,nirvana::ir::Place::Memory{..})))
    ));
    assert_eq!(statement("switch ("), statement("case 0x"));
    for (output, call) in [
        (c, "assert(nirvana_readable(PTR,observed,BASE,SIZE)==pc);"),
        (
            result,
            r#"struct nirvana_result r = nirvana_readable(PTR,observed,BASE,SIZE);
            assert(r.pc==pc && r.returned==(i<3));
            if(r.returned) assert(r.rax==0);"#,
        ),
    ] {
        // A patched target can equal the RET address without passing the
        // guard. The returned bit must remain clear in that case.
        let harness = format!(
            r#"
#include <stdio.h>
#include <assert.h>
#include <string.h>
#define BASE UINT64_C({base})
#define SIZE {size}
#define PTR UINT64_C({ptr})
static uint8_t start[SIZE], expected[SIZE], observed[SIZE];
int main(void) {{
    assert(fread(start,1,SIZE,stdin)==SIZE);
    uint64_t targets[]={{{a},{b},{c},17,{ret}}};
    for(unsigned i=0;i<5;i++) {{
        memcpy(expected,start,SIZE);
        memset(expected+(PTR-BASE),0,32);
        memcpy(expected+{table_offset},&targets[i],8);
        memcpy(observed,expected,SIZE);
        if(i<3) expected[PTR-BASE+8*(i+1)]=123;
        uint64_t pc=i==3?17:{ret};
        {call}
        assert(!memcmp(observed,expected,SIZE));
    }}
}}
"#,
            base = m.image.memory_base,
            size = m.image.memory.len(),
            ptr = fixture::state_address(&m),
            table_offset = m.image.memory_offset(table.table, 8).unwrap(),
            a = table.entries[0].target,
            b = table.entries[1].target,
            c = table.entries[2].target
        );
        std::fs::write(&source, output.code + &harness).unwrap();
        check_region(&source, &test, &m, &[]);
    }
}

#[test]
fn region_slot_validates_the_initial_image_and_stops_before_a_shared_store() {
    use nirvana::codegen::module_region::recover_slot;
    use std::{process::Command, time::Duration};

    let scratch = native::Scratch::new();
    let asm = scratch.0.join("slots.S");
    let binary = scratch.0.join("slots");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    mov (%rdi),%rax
    and $3,%eax
    lea table(%rip),%rdx
    jmp *(%rdx,%rax,8)
.Lfirst:
    mov (%rdi),%eax
    cmp $7,%eax
    jle .Lshared
    mov %eax,4(%rdi)
    jmp .Lshared
.Lsecond:
    mov $42,%eax
    jmp .Lshared
.Lthird:
    jmp *8(%rdi)
.Lshared:
    movl $17,8(%rdi)
    ret
.size fixture,.-fixture
.data
.align 8
table:
    .quad .Lfirst,.Lsecond,.Lthird,.Lfirst
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let mut m = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let [table] = m.jump_tables.as_mut_slice() else {
        panic!("expected one table")
    };
    assert_eq!(table.entries.len(), 4);
    let entry = table.entries[0].target;
    table.entries.reverse();
    let region = recover_slot(&m, 3).unwrap();
    let cfg = region.program().cfg();
    assert_eq!(cfg.block(cfg.entry()).start, entry);
    assert_eq!(region.boundaries().len(), 1);
    let (&shared, &kind) = region.boundaries().first_key_value().unwrap();
    assert_eq!(kind, "shared continuation");
    assert!(region.guards().is_empty());
    let c = region.emit_result().unwrap();
    assert_eq!(c.parameters, [nirvana::ir::Reg(7)]);
    assert!(c.code.contains("slots [3]"));
    assert!(c.code.contains(&format!(".pc = UINT64_C({shared:#x})")));
    let source = region.emit().unwrap();
    assert!(
        source
            .code
            .contains(&format!("return UINT64_C({shared:#x});"))
    );
    let harness = format!(
        r#"
#include <assert.h>
#include <string.h>
int main(void) {{
    uint32_t words[]={{0,1,7,8,255,0x7fffffff,0x80000000,0xffffffff}};
    for (unsigned i=0; i<sizeof(words)/sizeof(words[0]); ++i) {{
        uint8_t memory[12] = {{0}};
        memcpy(memory,&words[i],4);
        memory[4]=99;
        struct nirvana_result r=nirvana_readable(32,memory,32,sizeof(memory));
        assert(!r.returned && r.pc=={shared});
        uint32_t stored;
        memcpy(&stored,memory+4,4);
        assert(stored==(words[i]>7 && words[i]<0x80000000 ? words[i] : 99) && memory[8]==0);
    }}
}}
"#
    );
    let source = scratch.0.join("slots.c");
    let test = scratch.0.join("check");
    std::fs::write(&source, c.code + &harness).unwrap();
    compile_region(&source, &test, None, &[]);

    // A direct prefix can reach a real RET. A computed exit is still
    // evaluated even if its runtime destination coincides with that RET.
    let second = recover_slot(&m, 1).unwrap();
    let (&ret, &kind) = second.boundaries().first_key_value().unwrap();
    assert_eq!(kind, "RET");
    let third = recover_slot(&m, 2).unwrap();
    assert!(third.boundaries().is_empty());
    let dynamic = third.emit_result().unwrap();
    assert_eq!(dynamic.parameters, [nirvana::ir::Reg(7)]);
    let harness = format!(
        r#"
#include <assert.h>
#include <string.h>
int main(void) {{
    uint64_t pc={ret};
    uint8_t memory[16] = {{0}};
    memcpy(memory+8,&pc,8);
    struct nirvana_result r=nirvana_readable(32,memory,32,sizeof(memory));
    assert(!r.returned && r.pc==pc);
}}
"#
    );
    std::fs::write(&source, dynamic.code + &harness).unwrap();
    compile_region(&source, &test, None, &[]);

    let cli = |args: &[&str]| {
        native::command_output(
            Command::new(env!("CARGO_BIN_EXE_nirvana"))
                .arg(&binary)
                .args(["--symbol", "fixture"])
                .args(args),
            None,
            Duration::from_secs(5),
        )
    };
    for mode in ["module-region-c", "module-result-c"] {
        let result = cli(&["--emit", mode, "--region-slot", "3"]);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(String::from_utf8_lossy(&result.stdout).contains("slots [3]"));
    }
    for args in [
        &["--emit", "module-c", "--region-slot", "0"][..],
        &["--emit", "module-region-c", "--region-slot", "4"],
        &[
            "--emit",
            "module-region-c",
            "--region-slot",
            "0",
            "--region-slot",
            "1",
        ],
    ] {
        let result = cli(args);
        assert!(!result.status.success() && result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("slot"));
    }
    assert!(recover_slot(&m, u64::MAX).unwrap_err().contains("overflow"));
    m.jump_tables.push(m.jump_tables[0].clone());
    assert!(recover_slot(&m, 0).unwrap_err().contains("unique"));
    m.jump_tables.pop();
    m.jump_tables[0].entries[1].target ^= 1;
    assert!(recover_slot(&m, 0).unwrap_err().contains("initial image"));
    m.jump_tables[0].entries[1].target ^= 1;
    m.jump_tables[0].entries[1].address += 1;
    assert!(recover_slot(&m, 0).unwrap_err().contains("initial image"));
    m.jump_tables.clear();
    assert!(recover_slot(&m, 0).unwrap_err().contains("no table"));
}

#[test]
fn slot_executes_register_lanes_and_exits_before_a_checked_vector_access() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("vector-slots.S");
    let binary = scratch.0.join("vector-slots");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    and $3,%eax
    lea table(%rip),%rdx
    jmp *(%rdx,%rax,8)
.Lvector:
    movd %xmm0,%eax
    movq %rax,%xmm1
    paddq %xmm1,%xmm1
    paddq %xmm1,%xmm1
    paddq %xmm1,%xmm1
    movq %xmm1,%rax
    mov %rax,8(%rdi)
    movaps %xmm3,(%rdi)
    ret
.Lone:
    mov $1,%eax
    ret
.Ltwo:
    mov $2,%eax
    ret
.size fixture,.-fixture
.data
.align 8
table:
    .quad .Lvector,.Lone,.Ltwo,.Lvector
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let m = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let region = nirvana::codegen::module_region::recover_slot(&m, 0).unwrap();
    let pc = m
        .program
        .instructions()
        .iter()
        .find(|i| matches!(i,module_ir::Instruction::Vector(v) if v.memory.is_some()))
        .unwrap()
        .address();
    assert_eq!(region.boundaries().len(), 1);
    assert_eq!(region.boundaries()[&pc], "module effect");
    let c = region.emit_result().unwrap();
    assert_eq!(c.parameters, [nirvana::ir::Reg(7), nirvana::ir::Reg(32)]);
    let harness = format!(
        r#"
#include <assert.h>
#include <string.h>
int main(void) {{
    uint64_t inputs[]={{0,1,0xffffffff,UINT64_C(0x12345678ffffffff),UINT64_MAX}};
    for (size_t i=0;i<sizeof(inputs)/sizeof(inputs[0]);++i) {{
        uint8_t memory[16]={{0}},expected[16]={{0}};
        uint64_t shifted=(inputs[i] & UINT64_C(0xffffffff)) << 3;
        memcpy(expected+8,&shifted,8);
        struct nirvana_result r=nirvana_readable(33,inputs[i],memory,33,sizeof(memory));
        assert(!r.returned && r.pc=={pc});
        assert(!memcmp(memory,expected,sizeof(memory)));
    }}
}}
"#
    );
    let source = scratch.0.join("vector.c");
    std::fs::write(&source, c.code + &harness).unwrap();
    compile_region(&source, &scratch.0.join("check-vector"), None, &[]);
}

#[test]
fn shared_exit_notes_require_exact_result_sites_and_a_contiguous_writeback() {
    use nirvana::codegen::module_region::recover_slot;
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("exit.S");
    let binary = scratch.0.join("exit");
    let source = r#"
.text
.globl fixture
.type fixture,@function
fixture:
    mov (%rdi),%eax
    and $3,%eax
    lea table(%rip),%rdx
    jmp *(%rdx,%rax,8)
.Lfirst:
    cmpl $0,4(%rdi)
    je .Lzero
    jmp .Lnegative
.Lsecond:
    cmpl $1,4(%rdi)
    je .Lzero
    jmp .Lnegative
.Lzero:
    xor %eax,%eax
    jmp .Ljoin
.Lnegative:
    mov $-7,%eax
.Ljoin:
    movl $42,8(%rdi)
    movl $33,12(%rdi)
    ret
.size fixture,.-fixture
.data
.align 8
table:
    .quad .Lfirst,.Lsecond,.Ljoin,.Lfirst
.section .note.GNU-stack,"",@progbits
"#;
    let build = |code: &str| {
        std::fs::write(&asm, code).unwrap();
        fixture::build("cc", &asm, &binary, "-O2", false);
        module_ir::lift_elf(
            &std::fs::read(&binary).unwrap(),
            "fixture",
            LinkedOptions {
                load_bias: 0,
                stack_size: 4096,
            },
        )
        .unwrap()
    };
    let mut m = build(source);
    let region = recover_slot(&m, 0).unwrap();
    assert_eq!(region.boundaries().len(), 2);
    let join = m.jump_tables[0].entries[2].target;
    let header = |text: &str| text.split_once("#include").unwrap().0.to_string();
    let c = region.emit().unwrap();
    let body = c.code.split_once("#include").unwrap().1;
    for output in [&c.code, &region.emit_result().unwrap().code] {
        let text = header(output);
        for value in [0, -7] {
            assert!(
                text.contains(&format!("eax is set to {value} (i32) before {join:#x}.")),
                "{text}"
            );
        }
        assert!(
            text.contains(&format!(
                "At {join:#x} the fallthrough path writes 8 bytes at r[7]+0x8..0xf"
            )),
            "{text}"
        );
        assert!(
            !output
                .split_once(" nirvana_readable(")
                .unwrap()
                .1
                .contains("write32(")
        );
    }
    // The actual executable effects still match the original lift. If
    // the initial bytes disagree, never attach the stale EAX value.
    let producer = *region.boundaries().keys().last().unwrap();
    let offset = m.image.memory_offset(producer, 5).unwrap();
    m.image.memory[offset + 1] ^= 1;
    let changed = recover_slot(&m, 0).unwrap().emit().unwrap();
    assert!(!header(&changed.code).contains("eax is set"));
    assert_eq!(changed.code.split_once("#include").unwrap().1, body);
    for broken in [
        source.replace("12(%rdi)", "16(%rdi)"),
        source.replace("    ret", "    mov $9,%eax\n    ret"),
        source.replace("mov $-7,%eax", "mov $0,%eax"),
        source.replace("    movl $33", "    add $4,%rdi\n    movl $33"),
    ] {
        let m = build(&broken);
        let c = recover_slot(&m, 0).unwrap().emit().unwrap();
        assert!(
            !header(&c.code).contains("the fallthrough path writes"),
            "{}",
            c.code
        );
        assert!(!header(&c.code).contains("eax is set"));
    }
}

#[test]
fn nested_refill_tests_a_signed_count_and_rejoins_the_outer_iteration() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("nested.S");
    let binary = scratch.0.join("nested");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    mov (%rdi),%ecx
    mov 4(%rdi),%eax
.Louter:
    mov %ecx,8(%rdi)
.Linner:
    cmp $7,%eax
    jg .Lready
    add $8,%eax
    mov %eax,4(%rdi)
    jmp .Linner
.Lready:
    sub $8,%eax
    mov %eax,4(%rdi)
    add $1,%ecx
    cmp $3,%ecx
    jl .Louter
    mov %eax,12(%rdi)
    ret
.size fixture,.-fixture
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let m = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let region = nirvana::codegen::module_region::recover(&m).unwrap();
    let (&ret, &kind) = region.boundaries().first_key_value().unwrap();
    assert_eq!(kind, "RET");
    let c = region.emit().unwrap();
    assert_eq!(c.parameters, [nirvana::ir::Reg(7)]);
    let body = c.code.split_once("uint64_t nirvana_readable(").unwrap().1;
    assert!(
        !body.contains("goto ") && body.contains("while (nirvana_signed32("),
        "{body}"
    );
    let harness = format!(
        r#"
#include <assert.h>
#include <string.h>
int main(void) {{
    for (uint32_t start=0;start<4;++start) {{
        for (int n=-9;n<256;++n) {{
            uint32_t words[4]={{start,(uint32_t)n,99,77}};
            uint8_t memory[sizeof(words)];
            memcpy(memory,words,sizeof(words));
            int bits=n;
            uint32_t i=start;
            do {{
                words[2]=i;
                while(bits<=7) bits+=8;
                bits-=8;
                ++i;
            }} while (i<3);
            words[1]=words[3]=(uint32_t)bits;
            assert(nirvana_readable(32,memory,32,sizeof(memory))=={ret});
            assert(!memcmp(memory,words,sizeof(words)));
        }}
    }}
}}
"#
    );
    let source = scratch.0.join("nested.c");
    std::fs::write(&source, c.code + &harness).unwrap();
    compile_region(&source, &scratch.0.join("check-nested"), None, &[]);
}

#[test]
fn region_c_compares_only_the_low_signed_words_of_live_inputs() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("signed.S");
    let binary = scratch.0.join("signed");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    cmp %esi,%edx
    jle .Lskip
    movb $42,(%rdi)
.Lskip:
    test %esi,%esi
    jg .Ldone
    movb $123,1(%rdi)
.Ldone:
    ret
.size fixture,.-fixture
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let m = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let region = nirvana::codegen::module_region::recover(&m).unwrap();
    let c = region.emit().unwrap();
    let body = c.code.split_once("uint64_t nirvana_readable(").unwrap().1;
    assert_eq!(
        c.parameters,
        [
            nirvana::ir::Reg(2),
            nirvana::ir::Reg(6),
            nirvana::ir::Reg(7)
        ]
    );
    assert!(
        body.matches("nirvana_signed32(").count() >= 3 && !body.contains(" >> 31"),
        "{body}"
    );
    let harness = r#"
#include <assert.h>
int main(void) {
    int32_t values[]={INT32_MIN,INT32_MIN+1,-7,-1,0,1,7,INT32_MAX-1,INT32_MAX};
    for (size_t i=0;i<sizeof(values)/sizeof(values[0]);i++) {
        for (size_t j=0;j<sizeof(values)/sizeof(values[0]);j++) {
            uint64_t x=UINT64_C(0xaaaa000000000000)|(uint32_t)values[i];
            uint64_t y=UINT64_C(0x5555000000000000)|(uint32_t)values[j];
            uint8_t memory[2]={0};
            (void)nirvana_readable(x,y,32,memory,32,sizeof(memory));
            assert(memory[0]==(values[i]>values[j]?42:0));
            assert(memory[1]==(values[j]<=0?123:0));
        }
    }
}
"#;
    let source = scratch.0.join("signed.c");
    std::fs::write(&source, c.code + harness).unwrap();
    compile_region(&source, &scratch.0.join("check-signed"), None, &[]);
}

#[test]
fn an_entry_ending_at_calls_has_no_post_call_memory_or_return_sites() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("calls.S");
    let binary = scratch.0.join("calls");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    test %rdi,%rdi
    jz .Lzero
    call helper
    mov (%rdi),%rax
    ret
.Lzero:
    call helper
    ret
.size fixture,.-fixture
.type helper,@function
helper:
    ret
.size helper,.-helper
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let m = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let region = nirvana::codegen::module_region::recover(&m).unwrap();
    let calls: Vec<_> = region
        .boundaries()
        .iter()
        .map(|(&pc, &kind)| {
            assert_eq!(kind, "CALL");
            pc
        })
        .collect();
    assert_eq!(calls.len(), 2);
    assert_eq!(region.program().instructions().len(), 4);
    assert!(!region.program().uses_memory());
    let source = scratch.0.join("calls.c");
    for (c, suffix) in [
        (region.emit().unwrap(), ""),
        (region.emit_result().unwrap(), ".pc"),
    ] {
        assert_eq!(c.parameters, [nirvana::ir::Reg(7)]);
        assert!(!c.uses_memory && !c.code.contains("Stop before RET"));
        let harness = format!(
            "\nint main(void) {{ return nirvana_readable(1){suffix} != {} || nirvana_readable(0){suffix} != {}; }}\n",
            calls[0], calls[1]
        );
        std::fs::write(&source, c.code + &harness).unwrap();
        compile_region(&source, &scratch.0.join("check-calls"), None, &[]);
    }
}

#[test]
fn ordinary_and_large_entries_preserve_vector_preflight_and_the_physical_site_bound() {
    use nirvana::codegen::module_region;
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("long.S");
    let binary = scratch.0.join("long");
    let build = |count| {
        std::fs::write(
            &asm,
            format!(
                r#"
.text
.globl fixture
.type fixture,@function
fixture:
    .rept {count}
    nop
    .endr
    movdqu (%rdi),%xmm0
    movaps %xmm0,16(%rdi)
    mov (%rdi),%rax
    ret
.size fixture,.-fixture
.section .note.GNU-stack,"",@progbits
"#
            ),
        )
        .unwrap();
        fixture::build("cc", &asm, &binary, "-O2", false);
        module_ir::lift_elf(
            &std::fs::read(&binary).unwrap(),
            "fixture",
            LinkedOptions {
                load_bias: 0,
                stack_size: 4096,
            },
        )
        .unwrap()
    };
    for padding in [0, 2050] {
        check_vector_entry(&build(padding), padding, &scratch.0);
    }
    assert_eq!(
        module_region::recover(&build(4093)).unwrap_err(),
        "region source instruction limit"
    );
}

fn check_vector_entry(m: &Module, padding: usize, scratch: &std::path::Path) {
    use nirvana::{
        ir::{Reg, RunStatus},
        module_ir::Limit,
    };
    let region = nirvana::codegen::module_region::recover(m).unwrap();
    assert_eq!(region.boundaries().len(), 1);
    let (&ret, &kind) = region.boundaries().first_key_value().unwrap();
    assert_eq!(kind, "RET");
    if padding == 0 {
        assert!(region.runs().is_empty());
    } else {
        assert_eq!(
            region.runs().values().map(Vec::len).sum::<usize>(),
            padding + 3
        );
    }
    let c = region.emit_result().unwrap();
    assert_eq!(c.parameters, [Reg(7)]);
    for (base, len) in [(32, 32), (33, 32), (32, 24), (32, 15)] {
        let mut args = m.initial_registers();
        args[7] = base;
        let mem = (1..=len).collect::<Vec<u8>>();
        let original = m
            .program
            .run_from(
                m.program.entry(),
                &args,
                base,
                &mem,
                Limits {
                    instructions: padding + 3,
                    imports: 0,
                },
                &mut RejectImports,
            )
            .unwrap();
        let count = args.len();
        args.resize(region.program().register_count(), 0);
        let view = region
            .program()
            .run_with_memory(&args, base, &mem, 4096)
            .unwrap();
        match (original.status, view.status) {
            (Status::Suspended(Limit::Instructions), RunStatus::Returned(pc)) => {
                assert_eq!((base, len, pc), (32, 32, ret));
                assert_eq!(&view.state.memory[16..], &mem[..16]);
            }
            (Status::Alignment(f) | Status::Fault(f), RunStatus::Fault(other)) => {
                assert_ne!((base, len), (32, 32));
                assert_eq!(module_ir::Fault::from(other), f);
                assert_eq!(f.width, 16);
                assert_eq!(view.state.memory, mem);
            }
            pair => panic!("base={base} len={len}: {pair:?}"),
        }
        assert_eq!(view.state.memory, original.state.memory);
        assert_eq!(&view.state.registers[..count], &original.state.registers);
    }
    let source = scratch.join("long.c");
    let checks = r#"
#include <assert.h>
#include <setjmp.h>
#include <string.h>
static jmp_buf fault;
static uint8_t mem[32];
_Noreturn void __wrap_abort(void) { longjmp(fault, 1); }
static void invalid(uint64_t base, uint64_t size) {
    uint8_t before[32];
    memcpy(before, mem, sizeof(mem));
    if (setjmp(fault) == 0) {
        (void)nirvana_readable(base, mem, base, size);
        assert(0);
    }
    assert(!memcmp(mem, before, sizeof(mem)));
}
"#;
    let harness = format!(
        r#"
{checks}
int main(void) {{
    for (int i=0;i<16;i++) mem[i]=(uint8_t)(i+1);
    invalid(33,32);
    invalid(32,24);
    invalid(32,15);
    struct nirvana_result r=nirvana_readable(32,mem,32,sizeof(mem));
    assert(r.returned && r.pc=={ret} && r.rax==UINT64_C(0x0807060504030201));
    assert(!memcmp(mem,mem+16,16));
}}
"#
    );
    std::fs::write(&source, c.code + &harness).unwrap();
    compile_region(
        &source,
        &scratch.join("check-long"),
        None,
        &["-Wl,--wrap=abort"],
    );
    let pc_harness = format!(
        r#"
{checks}
int main(void) {{
    for (int i=0;i<16;i++) mem[i]=(uint8_t)(i+1);
    invalid(33,32);
    invalid(32,24);
    invalid(32,15);
    assert(nirvana_readable(32,mem,32,sizeof(mem))=={ret});
    assert(!memcmp(mem,mem+16,16));
}}
"#
    );
    std::fs::write(&source, region.emit().unwrap().code + &pc_harness).unwrap();
    compile_region(
        &source,
        &scratch.join("check-long"),
        None,
        &["-Wl,--wrap=abort"],
    );
}

#[test]
fn word_slices_mask_both_counts_even_for_zero_and_word_width() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("slices.S");
    let binary = scratch.0.join("slices");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    movl (%rdi),%eax
    movl 4(%rdi),%ecx
    movl 8(%rdi),%edx
    movl %eax,16(%rdi)
    movl %ecx,20(%rdi)
    movl %edx,24(%rdi)
    shrl %cl,%eax
    movl %edx,%ecx
    movl $1,%esi
    shll %cl,%esi
    subl $1,%esi
    andl %esi,%eax
    movl %eax,12(%rdi)
    ret
.size fixture,.-fixture
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let module = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let region = nirvana::codegen::module_region::recover(&module).unwrap();
    let c = region.emit().unwrap();
    let body = c.code.split_once("uint64_t nirvana_readable(").unwrap().1;
    assert_eq!(c.parameters, [nirvana::ir::Reg(7)]);
    assert!(
        body.contains("UINT32_C(1) <<") && body.matches(" & 31)").count() >= 2,
        "{body}"
    );
    let harness = r#"
#include <assert.h>
#include <string.h>
int main(void) {
    uint32_t data[] = {0, 1, UINT32_MAX, UINT32_C(0x80000000), UINT32_C(0xa5bd8731)};
    for (unsigned i=0; i<sizeof(data)/sizeof(*data); ++i) {
        for (unsigned off=0; off<64; ++off) {
            for (unsigned width=0; width<64; ++width) {
                uint32_t m[7]={data[i],UINT32_C(0xab000000)|off,UINT32_C(0xcd000000)|width,0,0,0,0};
                (void)nirvana_readable(32,(uint8_t*)m,32,sizeof m);
                uint32_t mask=(UINT64_C(1)<<(width%32))-1;
                assert(m[3]==((data[i]>>(off%32)) & mask));
                assert(memcmp(m,m+4,3*sizeof(*m))==0);
            }
        }
    }
    return 0;
}
"#;
    let src = scratch.0.join("slices.c");
    std::fs::write(&src, c.code + harness).unwrap();
    compile_region(&src, &scratch.0.join("check-slices"), None, &[]);
}

// The same high part feeds a low-word store and a full-width store. The
// mask may be dropped at the former but remains observable at the latter.
#[test]
fn word_packs_and_differences_wrap_only_at_the_observed_destination() {
    let scratch = native::Scratch::new();
    let asm = scratch.0.join("words.S");
    let binary = scratch.0.join("words");
    std::fs::write(
        &asm,
        r#"
.text
.globl fixture
.type fixture,@function
fixture:
    movl (%rdi), %eax
    movzbl 4(%rdi), %edx
    movl %eax, 8(%rdi)
    movl %edx, 12(%rdi)
    movl %eax, %ecx
    shll $8, %ecx
    orl %edx, %ecx
    movl %ecx, 16(%rdi)
    movl %eax, %ecx
    subl $11, %ecx
    movl %ecx, 20(%rdi)
    movl %eax, %ecx
    addl $-5, %ecx
    movl %ecx, 24(%rdi)
    movl %eax, %ecx
    subl %edx, %ecx
    movl %ecx, 28(%rdi)
    movq %rax, %rcx
    shlq $8, %rcx
    orq %rdx, %rcx
    movq %rcx, 32(%rdi)
    movl %eax, %ecx
    shll $8, %ecx
    orq %rdx, %rcx
    movq %rcx, 40(%rdi)
    ret
.size fixture,.-fixture
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fixture::build("cc", &asm, &binary, "-O2", false);
    let module = module_ir::lift_elf(
        &std::fs::read(&binary).unwrap(),
        "fixture",
        LinkedOptions {
            load_bias: 0,
            stack_size: 4096,
        },
    )
    .unwrap();
    let c = nirvana::codegen::module_region::recover(&module)
        .unwrap()
        .emit()
        .unwrap();
    let body = c.code.split_once("uint64_t nirvana_readable(").unwrap().1;
    assert_eq!(c.parameters, [nirvana::ir::Reg(7)]);
    let field = |offset| {
        body.lines()
            .find(|l| l.contains(&format!("arg0 + {offset},")))
            .unwrap_or_else(|| panic!("{body}"))
    };
    assert!(
        field(16).contains("<< 8) | ") && !field(16).contains("0xffffffff"),
        "{body}"
    );
    assert!(
        field(20).contains(" - 11") && !field(20).contains("(uint64_t)"),
        "{body}"
    );
    assert!(field(24).contains(" - 5"), "{body}");
    let harness = r#"
#include <assert.h>
#include <string.h>
int main(void) {
    const uint32_t words[] = {0,1,5,11,UINT32_MAX,UINT32_C(0x80000000),UINT32_C(0xa57b9832)};
    for (unsigned i=0; i<sizeof(words)/sizeof(*words); ++i)
        for (uint32_t byte=0; byte<256; ++byte) {
            uint32_t word=words[i], m[12]={word,UINT32_C(0xa50000)|byte};
            (void)nirvana_readable(32,(uint8_t*)m,32,sizeof m);
            uint64_t full=((uint64_t)word << 8) | byte, got[2];
            memcpy(got,m+8,sizeof got);
            assert(m[2]==word && m[3]==byte && m[4]==(uint32_t)full);
            assert(m[5]==word-11 && m[6]==word-5 && m[7]==word-byte);
            assert(got[0]==full && got[1]==(uint32_t)full);
        }
    return 0;
}
"#;
    let src = scratch.0.join("words.c");
    std::fs::write(&src, c.code + harness).unwrap();
    compile_region(&src, &scratch.0.join("check-words"), None, &[]);
}

#[test]
fn entry_guards_keep_reads_conditional_and_fold_only_pure_tests() {
    for (nested, second, third) in [
        (true, "cmpb $2,1(%rdi)", "cmpb $3,2(%rdi)"),
        (false, "cmpq $2,%rsi", "cmpq $3,%rdx"),
    ] {
        let scratch = native::Scratch::new();
        let asm = scratch.0.join("tests.S");
        let binary = scratch.0.join("tests");
        std::fs::write(
            &asm,
            format!(
                r#"
.text
.globl fixture
.type fixture,@function
fixture:
    cmpb $1,(%rdi)
    jne .Ldone
    {second}
    jne .Ldone
    {third}
    je .Ldone
    movb $123,(%rdi)
.Ldone:
    movzbl (%rdi),%eax
    ret
.size fixture,.-fixture
.section .note.GNU-stack,"",@progbits
"#
            ),
        )
        .unwrap();
        fixture::build("cc", &asm, &binary, "-O2", false);
        let m = module_ir::lift_elf(
            &std::fs::read(&binary).unwrap(),
            "fixture",
            LinkedOptions {
                load_bias: 0,
                stack_size: 4096,
            },
        )
        .unwrap();
        let region = nirvana::codegen::module_region::recover(&m).unwrap();
        let (&ret, &kind) = region.boundaries().first_key_value().unwrap();
        assert_eq!(kind, "RET");
        let c = region.emit_result().unwrap();
        let (mapped, sites) = region.emit_result_with_sites().unwrap();
        assert_eq!(c.code, mapped.code);
        for (index, line) in mapped.code.lines().enumerate() {
            let line = line.trim_start();
            if line.starts_with("return (struct nirvana_result)") {
                assert_eq!(sites[&(index + 1)], vec![ret]);
            }
            if line.starts_with("if (") && line.contains(" && ") {
                assert!(sites[&(index + 1)].len() >= 2, "{line}");
            }
        }
        let mut arguments = String::new();
        for &nirvana::ir::Reg(r) in &c.parameters {
            arguments.push_str(match r {
                7 => "32, ",
                6 if !nested => "b, ",
                2 if !nested => "c, ",
                _ => panic!("unexpected input register {r}"),
            });
        }
        let body = c
            .code
            .split_once("struct nirvana_result nirvana_readable(")
            .unwrap()
            .1;
        assert!(!body.contains("goto "), "{body}");
        assert_eq!(
            body.matches("if (").count(),
            if nested { 3 } else { 1 },
            "{body}"
        );
        assert_eq!(
            body.matches(" && ").count(),
            if nested { 0 } else { 2 },
            "{body}"
        );
        let harness = format!(
            r#"
#include <assert.h>
int main(void) {{
    for (unsigned a = 0; a < 5; ++a)
    for (unsigned b = 0; b < 5; ++b)
    for (unsigned c = 0; c < 5; ++c) {{
        uint8_t memory[] = {{a, b, c}};
        unsigned bytes = a != 1 ? 1 : b != 2 ? 2 : 3;
        unsigned value = (a == 1 && b == 2 && c != 3) ? 123 : a;
        struct nirvana_result r = nirvana_readable({arguments}memory, 32, bytes);
        assert(r.returned == 1 && r.pc == {ret} && r.rax == value);
        assert(memory[0] == value && memory[1] == b && memory[2] == c);
    }}
}}
"#
        );
        let source = scratch.0.join("tests.c");
        std::fs::write(&source, c.code + &harness).unwrap();
        compile_region(&source, &scratch.0.join("check-tests"), None, &[]);
    }
}
