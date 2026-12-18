//! bzip2 1.0.8, built as in large-module-entries-v2. Stop before allocation.
use crate::support::native;
use nirvana::{
    linked_elf::LinkedOptions,
    module_ir::{self, Limit, Limits, RejectImports, Status},
};
use std::fmt::Write;

#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn header_wait_and_instruction_suspension() {
    let path = std::env::var_os("NIRVANA_BZIP2_ELF").expect("set NIRVANA_BZIP2_ELF");
    let m = module_ir::lift_elf(
        &std::fs::read(path).unwrap(),
        "BZ2_decompress",
        LinkedOptions {
            load_bias: 0x10000,
            stack_size: 131072,
        },
    )
    .unwrap();
    let entry = m.program.entry();
    assert_eq!(entry, 0x19bd0);
    let [table] = m.jump_tables.as_slice() else {
        panic!("expected one state table")
    };
    assert_eq!(
        (table.branch, table.table, table.entries.len()),
        (0x19cf1, 0x25418, 40)
    );
    let base = m.image.memory_base;
    let state = m.image.stack_pointer - 0x18000;
    let stream = state + 0x10000;
    let data = stream + 128;
    let d = m.image.memory_offset(state, 0x10000).unwrap();
    let z = m.image.memory_offset(stream, 132).unwrap();
    let mut initial = m.initial_registers();
    initial[7] = state;
    let mut memory = m.image.memory.clone();
    memory[d..d + 8].copy_from_slice(&stream.to_le_bytes());
    memory[d + 8] = 10;
    memory[d + 0xfa24..d + 0xfa90].fill(0xa5);
    memory[z..z + 8].copy_from_slice(&data.to_le_bytes());
    memory[z + 128..z + 132].copy_from_slice(b"BZh!");
    let mut expected = Vec::new();
    let mut input = String::new();
    let mut buffer = 0u32;
    for (i, (byte, target)) in b"BZh!"
        .iter()
        .zip([0x19cf8, 0x1b150, 0x1b0e0, 0x1b6a0])
        .enumerate()
    {
        if i > 0 {
            assert_eq!(table.entries[i - 1].target, target);
        }
        memory[z + 8] = 1;
        let mut regs = initial.clone();
        let mut pc = entry;
        let mut trace = Vec::new();
        // Distinguish a host stop before the state handler and within the
        // common save sequence from the guest's normal "need input" RET.
        for stop in [target, 0x1b2fe, 0x1b33b, 0] {
            let run = |budget| {
                m.program
                    .run_from(
                        pc,
                        &regs,
                        base,
                        &memory,
                        Limits {
                            instructions: budget,
                            imports: 0,
                        },
                        &mut RejectImports,
                    )
                    .unwrap()
            };
            let full = run(1024);
            let budget = if stop == 0 {
                1024
            } else {
                full.state
                    .trace
                    .iter()
                    .position(|p| *p == stop)
                    .unwrap_or_else(|| {
                        panic!(
                            "missing {stop:x} in chunk {i} with {:?} at {:x}",
                            full.status, full.pc
                        )
                    })
            };
            let report = if stop == 0 { full } else { run(budget) };
            let status = if stop == 0 {
                let result = if i == 3 { u64::from((-5i32) as u32) } else { 0 };
                assert_eq!(report.status, Status::Returned(result));
                0
            } else {
                assert_eq!(report.status, Status::Suspended(Limit::Instructions));
                assert_eq!(report.pc, stop);
                4
            };
            writeln!(input, "{budget}").unwrap();
            pc = report.pc;
            trace.extend(report.state.trace);
            memory = report.state.memory;
            regs = report.state.registers;
            let hash = memory.iter().fold(0xcbf29ce484222325u64, |h, b| {
                (h ^ u64::from(*b)).wrapping_mul(0x100000001b3)
            });
            let mut row = vec![status, pc, hash];
            row.extend_from_slice(&regs);
            expected.push(row);
            // A zeroed save area could hide a missing store. Change its first
            // word after the pause so the pending vector store must repair it.
            if stop == 0x1b2fe {
                memory[d + 0xfa24..d + 0xfa28].fill(0x5a);
            }
        }
        if i > 0 {
            assert!(trace.windows(2).any(|pair| pair == [table.branch, target]));
        }
        buffer = (buffer << 8) | u32::from(*byte);
        // Independent layout and results from DState, bz_stream and GET_BITS.
        let word = |o| u32::from_le_bytes(memory[o..o + 4].try_into().unwrap());
        assert_eq!(word(d + 8), (11 + i as u32).min(13));
        assert_eq!((word(d + 32), word(d + 36)), (buffer, 0));
        assert_eq!(&memory[d + 0xfa24..d + 0xfa90], &[0; 108]);
        assert_eq!(&memory[z..z + 8], &(data + i as u64 + 1).to_le_bytes());
        assert_eq!(
            (word(z + 8), word(z + 12), word(z + 16)),
            (0, i as u32 + 1, 0)
        );
    }
    let output = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    assert_eq!(output.report.local_fallback_functions, 0);
    assert_eq!(output.report.register_only_steps, 30);
    assert_eq!(output.report.guarded_tail_cases, 40);
    assert!(output.report.resume_bindings > 60_000);
    // The wait for Z starts with a register-only table target. It must
    // flow directly to the state store and the loop testing bsLive.
    let body = output
        .code
        .split_once("/* function BZ2_decompress at ")
        .unwrap()
        .1
        .split_once("nv_resume: ;")
        .unwrap()
        .0;
    let start = body.split_once("/* 0x1b150 */").unwrap().1;
    let (prefix, rest) = start.split_once("/* 0x1b19c */").unwrap();
    assert!(prefix.contains("/* 0x1b153 */"));
    assert!(!prefix.contains("goto nv_resume;"));
    assert!(!prefix.contains("goto nv_step_"));
    assert!(prefix.contains("for (;;) {"));
    let (iteration, _) = rest.split_once("/* 0x1b1a1 */").unwrap();
    // Follow the normal path from the source operand. The saved flags
    // remain authoritative when execution starts at the jump itself.
    let predicate = |pc: &str| {
        body.split_once(pc)
            .unwrap()
            .1
            .split("nv_step_")
            .next()
            .unwrap()
            .lines()
            .find_map(|line| line.trim().strip_prefix("nv_pending = "))
            .unwrap()
    };
    assert_eq!(predicate("/* 0x1b19c */"), "buffered_bits > 7;");
    assert_eq!(predicate("/* 0x1b164 */"), "input_remaining == 0;");
    assert!(iteration.contains("const int32_t buffered_bits = nirvana_signed32(v_"));
    assert!(iteration.contains("r[3]+0x24, load 0x1b150, store 0x1b17e"));
    assert!(iteration.contains("const uint32_t input_remaining = (uint32_t)v_"));
    assert!(iteration.contains("r[10]+0x8, load 0x1b160, store 0x1b192"));
    let byte = predicate("/* 0x1b1ac */");
    assert!(
        byte.starts_with("(uint8_t)v_") && byte.ends_with(" == 'Z';"),
        "{byte}"
    );
    assert!(iteration.contains("break;"));
    assert!(iteration.contains("/* 0x1b166 */"));
    assert!(iteration.contains("/* 0x1bd50 */"));
    // The shared writeback is reached with different EAX values. Keep
    // the order of the vector and scalar stores, including interior reentry.
    assert!(iteration.contains("_result_i32_0;"));
    assert!(body.contains("_result_i32_0: ; /* 0x1bab8 */"));
    assert!(body.contains("_result_i32_neg5: ; /* 0x1b144 */"));
    assert!(body.contains("eax = 0xfffffffb (i32 -5), writeback 0x1b260"));
    assert!(body.contains("eax = 0x0 (i32 0), writeback 0x1b260"));
    assert!(body.contains("writeback 0x1b260 if taken at 0x1b0cf"));
    assert!(body.contains("_result_i32_0: ; /* 0x1bdde */"));
    assert_eq!(body.matches("), writeback 0x1b260").count(), 20);
    let save = body
        .split_once("_writeback: ; /* 0x1b260 */")
        .unwrap()
        .1
        .split_once("/* 0x1b313 */")
        .unwrap()
        .0;
    assert!(
        save.contains("writeback r[3]+0xfa24..0xfa8f (108 bytes, 17 stores), r[0] to RET 0x1b33b")
    );
    assert_eq!(save.matches("/* field r[3]").count(), 17);
    assert!(
        save.find("field r[3]+0xfa88 (8 bytes)").unwrap()
            < save.find("field r[3]+0xfa24 (16 bytes)").unwrap()
    );
    assert!(body.matches("goto nv_step_").count() < 500);
    assert!(
        output
            .code
            .lines()
            .filter(|line| line.contains(" = r["))
            .count()
            < 16_384
    );
    let code = format!(
        r#"#define main nv_generated_entry
{}
#undef main
#include <assert.h>
#include <inttypes.h>
int main(void) {{
    struct nv_module *s=nv_create();
    assert(s);
    uint64_t initial[80], stream={stream}, data={data}, budget;
    memcpy(initial,s->r,sizeof initial);
    memcpy(s->memory+{d},&stream,8);
    s->memory[{d}+8]=10;
    memset(s->memory+{d}+0xfa24,0xa5,108);
    memcpy(s->memory+{z},&data,8);
    memcpy(s->memory+{z}+128,"BZh!",4);
    for(unsigned i=0;i<4;++i) {{
        s->memory[{z}+8]=1;
        memcpy(s->r,initial,sizeof initial);
        s->r[7]={state};s->pc={entry};s->imports_left=0;
        for(unsigned j=0;j<4;++j) {{
            assert(scanf("%" SCNu64,&budget)==1);
            s->instructions_left=budget;
            unsigned status=nv_run(s);
            uint64_t hash=UINT64_C(14695981039346656037);
            for(uint64_t k=0;k<s->size;++k)hash=(hash^s->memory[k])*UINT64_C(1099511628211);
            printf("%u %" PRIu64 " %" PRIu64,status,s->pc,hash);
            for(unsigned k=0;k<80;++k)printf(" %" PRIu64,s->r[k]);
            putchar(10);
            if(j==1)memset(s->memory+{d}+0xfa24,0x5a,4);
        }}
    }}
    free(s->memory);free(s);
}}
"#,
        output.code
    );
    let scratch = native::Scratch::new();
    let source = scratch.0.join("chunk.c");
    let exe = scratch.0.join("chunk");
    std::fs::write(&source, code).unwrap();
    for opt in ["-O0", "-O2"] {
        native::compile_c(&source, &exe, &[opt]);
        let actual = native::run_fields(&exe, &input, 83);
        assert_eq!(actual.len(), expected.len());
        for (i, (a, b)) in actual.iter().zip(&expected).enumerate() {
            assert_eq!(a, b, "{opt} observation {i}");
        }
    }
}
