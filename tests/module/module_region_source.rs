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
    for opt in ["-O0", "-O2"] {
        let mut flags = vec![opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"];
        flags.extend_from_slice(link);
        native::compile_c(src, exe, &flags);
        let result = native::run_output_bytes(
            exe,
            Some(&m.image.memory),
            std::time::Duration::from_secs(5),
        );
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
