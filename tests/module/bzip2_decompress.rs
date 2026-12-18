//! bzip2 1.0.8, built as in large-module-entries-v2. Stop before allocation.
use crate::support::native;
use nirvana::{
    ir::AccessKind,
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
            if stop == 0 {
                let result = if i == 3 { u64::from((-5i32) as u32) } else { 0 };
                assert_eq!(report.status, Status::Returned(result));
            } else {
                assert_eq!(report.status, Status::Suspended(Limit::Instructions));
                assert_eq!(report.pc, stop);
            }
            writeln!(input, "{budget}").unwrap();
            expected.push(observation(&report, budget));
            pc = report.pc;
            trace.extend(report.state.trace);
            memory = report.state.memory;
            regs = report.state.registers;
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
    check_state_dispatch(&m, state, stream, &mut expected, &mut input);
    check_refill_boundaries(&m, state, stream, &mut expected, &mut input);
    assert_eq!(expected.len(), 355);
    let tab = m.image.memory_offset(table.table, 160).unwrap();
    let output = nirvana::module_readable::emit_c_with_locals(&m).unwrap();
    assert_eq!(output.report.local_fallback_functions, 0);
    assert_eq!(output.report.register_only_steps, 30);
    assert_eq!(output.report.guarded_tail_cases, 40);
    // Every previously checked binding is still covered. Machine flags and
    // scratch values can stay in their canonical registers across a resume.
    assert_eq!(
        output.report.resume_bindings + output.report.canonical_resume_bindings,
        61_586
    );
    assert_eq!(output.report.canonical_resume_bindings, 2_240);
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
    assert_eq!(body.matches("if (!nv_begin_step(f, ").count(), 2686);
    let shared = body
        .split_once("nv_begin_step(f, 0x19cf1)")
        .unwrap()
        .1
        .split_once("s->pc=nv_target;")
        .unwrap()
        .1
        .split_once("unsigned nv_had_key_")
        .unwrap()
        .0;
    let defaults = output
        .code
        .split_once("/* function BZ2_decompress at ")
        .unwrap()
        .1
        .split_once("nv_resume: ;")
        .unwrap()
        .1
        .split_once("switch(s->pc)")
        .unwrap()
        .0;
    let reloads: Vec<_> = shared
        .lines()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    assert_eq!(reloads.len(), 24);
    for load in reloads {
        assert!(defaults.lines().any(|s| s.trim() == load), "{load}");
    }
    // The first step replaces r[1]. That value cannot be supplied by
    // either of the shared paths into the handler.
    let first = body
        .split_once("nv_begin_step(f, 0x1b150)")
        .unwrap()
        .1
        .split_once("nv_step_")
        .unwrap()
        .0;
    assert_eq!(
        first
            .lines()
            .filter(|s| s.trim_start().starts_with("v_"))
            .count(),
        4
    );
    assert!(
        first
            .split_once("nirvana_load(")
            .unwrap()
            .1
            .contains(" = r[1];")
    );
    // A relocated arm begins at the exact checked step, after a guard
    // that can still reject a stale key. The label must remain unique
    // in the whole body for instruction-budget reentry.
    let mut placed = 0;
    for (slot, row) in table.entries.iter().enumerate() {
        let pc = row.target;
        let guard = format!("if (nv_target != UINT64_C({pc:#x})) break;");
        if let Some((before, after)) = body.split_once(&guard) {
            let case = format!("case UINT64_C({slot}):");
            assert!(before.trim_end().ends_with(&case));
            let step = format!("if (!nv_begin_step(f, {pc:#x})) {{ return; }}");
            let line = after.trim_start().lines().next().unwrap();
            assert!(line.starts_with("nv_step_") && line.contains(&step));
            assert_eq!(body.matches(&step).count(), 1);
            placed += 1;
        }
    }
    assert_eq!(placed, 22);
    assert_eq!(body.matches("goto nv_step_").count(), 187);
    assert_eq!(body.matches("goto nv_resume;").count(), 14);
    // Initial state plus all 40 table states. Three variable-length reads
    // compare the required width against the count on the right.
    assert_eq!(body.matches("const int32_t buffered_bits = ").count(), 41);
    assert_eq!(
        body.matches("const uint32_t input_remaining = ").count(),
        41
    );
    assert_eq!(body.matches(" <= buffered_bits;").count(), 3);
    assert_eq!(
        body.lines()
            .filter(|line| line.contains("input_stream = r[") && line.contains("nirvana_load("))
            .count(),
        37
    );
    assert!(body.contains("load 0x19cfc via r[7] (copy 0x19be7), store 0x19d66"));
    assert!(body.contains("load 0x1b1d0, store 0x1b21a"));
    let start = body.split_once("nv_begin_step(f, 0x1b150)").unwrap().1;
    let (prefix, rest) = start.split_once("nv_begin_step(f, 0x1b19c)").unwrap();
    assert!(prefix.contains("nv_begin_step(f, 0x1b153)"));
    assert!(!prefix.contains("goto nv_resume;"));
    assert!(!prefix.contains("goto nv_step_"));
    assert!(prefix.contains("for (;;) {"));
    let (iteration, _) = rest.split_once("nv_begin_step(f, 0x1b1a1)").unwrap();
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
    assert_eq!(predicate("nv_begin_step(f, 0x1b19c)"), "buffered_bits > 7;");
    assert_eq!(
        predicate("nv_begin_step(f, 0x1b164)"),
        "input_remaining == 0;"
    );
    assert_eq!(predicate("nv_begin_step(f, 0x1b18a)"), "updated_word != 0;");
    assert!(iteration.contains("const uint32_t updated_word = nv_add_mem32("));
    assert!(iteration.contains("/* zero test at 0x1b196 */"));
    assert!(iteration.contains("const int32_t buffered_bits = nirvana_signed32(v_"));
    assert!(iteration.contains("r[3]+0x24, load 0x1b150, store 0x1b17e"));
    assert!(iteration.contains("const uint32_t input_remaining = (uint32_t)v_"));
    assert!(iteration.contains("r[10]+0x8, load 0x1b160, store 0x1b192"));
    let byte = predicate("nv_begin_step(f, 0x1b1ac)");
    assert!(
        byte.starts_with("(uint8_t)v_") && byte.ends_with(" == 'Z';"),
        "{byte}"
    );
    assert!(iteration.contains("break;"));
    assert!(iteration.contains("nv_begin_step(f, 0x1b166)"));
    assert!(iteration.contains("nv_begin_step(f, 0x1bd50)"));
    assert_eq!(iteration.matches("nv_add_mem32(").count(), 2);
    assert_eq!(iteration.matches("if (nv_pending)").count(), 3);
    for (pc, name) in [
        ("0x1b16c", "input_cursor"),
        ("0x1b16f", "bit_buffer"),
        ("0x1b172", "new_bit_count"),
        ("0x1b175", "remaining_bytes"),
        ("0x1b178", "input_byte"),
        ("0x1b17b", "shifted_buffer"),
        ("0x1b181", "next_cursor"),
        ("0x1b185", "refilled_buffer"),
    ] {
        let statement = iteration
            .split_once(pc)
            .unwrap()
            .1
            .lines()
            .nth(1)
            .unwrap()
            .trim();
        assert!(
            statement.starts_with(&format!("{name} = r[")),
            "{pc} {statement}"
        );
    }
    assert!(iteration.contains("nv_or32(r, (uint32_t)input_byte, (uint32_t)shifted_buffer)"));
    for flag in 16..=20 {
        assert!(!iteration.contains(&format!("r[{flag}]")));
    }
    // The shared writeback is reached with different EAX values. Keep
    // the order of the vector and scalar stores, including interior reentry.
    assert!(iteration.contains("_result_i32_0;"));
    assert!(body.contains("_result_i32_0: if (!nv_begin_step(f, 0x1bab8)) { return; }"));
    assert!(body.contains("_result_i32_neg5: if (!nv_begin_step(f, 0x1b144)) { return; }"));
    assert!(body.contains("eax = 0xfffffffb (i32 -5), writeback 0x1b260"));
    assert!(body.contains("eax = 0x0 (i32 0), writeback 0x1b260"));
    assert!(body.contains("writeback 0x1b260 if taken at 0x1b0cf"));
    assert!(body.contains("_result_i32_0: if (!nv_begin_step(f, 0x1bdde)) { return; }"));
    assert_eq!(body.matches("), writeback 0x1b260").count(), 20);
    let save = body
        .split_once("_writeback: if (!nv_begin_step(f, 0x1b260)) { return; }")
        .unwrap()
        .1
        .split_once("nv_begin_step(f, 0x1b313)")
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
static void observe(struct nv_module *s, uint64_t budget) {{
    uint64_t before=s->started;
    s->instructions_left=budget;
    unsigned status=nv_run(s);
    uint64_t hash=UINT64_C(14695981039346656037);
    for(uint64_t k=0;k<s->size;++k)hash=(hash^s->memory[k])*UINT64_C(1099511628211);
    printf("%u %" PRIu64 " %" PRIu64,status,s->pc,hash);
    uint64_t fields[]={{s->started-before,s->instructions_left,s->imports_left,
                       s->fault_address,s->fault_width,s->fault_access}};
    for(unsigned k=0;k<6;++k)printf(" %" PRIu64,fields[k]);
    for(unsigned k=0;k<80;++k)printf(" %" PRIu64,s->r[k]);
    putchar(10);
}}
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
            observe(s,budget);
            if(j==1)memset(s->memory+{d}+0xfa24,0x5a,4);
        }}
    }}
    free(s->memory);free(s);
    for(unsigned slot=0;slot<40;++slot) for(unsigned mode=0;mode<4;++mode) {{
        s=nv_create();assert(s);
        if(mode==2) memcpy(s->memory+{tab}+4*slot,s->memory+{tab}+4*((slot+1)%40),4);
        memset(s->memory+{d},0,65536);
        memset(s->memory+{z},0,160);
        memcpy(s->memory+{d},&stream,8);
        s->memory[{d}+8]=(uint8_t)(11+slot);
        int32_t negative=-8;
        memcpy(s->memory+{d}+36,&negative,4);
        if(mode==3) {{
            for(unsigned k=0;k<108;++k)
                s->memory[{d}+0xfa24+k]=(uint8_t)(17*k+slot+1);
            for(unsigned k=32;k<48;++k) s->r[k]=UINT64_C(0x1234567800000000)+k;
        }}
        uint32_t width=9;
        memcpy(s->memory+{d}+0xfa64,&width,4);
        memcpy(s->memory+{z},&data,8);
        s->memory[{z}+8]=1;
        memset(s->memory+{z}+12,0xff,4);
        s->memory[{z}+128]=0xff;
        s->r[7]={state};s->pc={entry};s->imports_left=0;
        for(unsigned i=0;i<1u+(mode==1)+2u*(mode==3);++i) {{
            assert(scanf("%" SCNu64,&budget)==1);
            observe(s,budget);
        }}
        free(s->memory);free(s);
    }}
    uint64_t cursor;
    uint32_t low,byte,count;
    while(scanf("%" SCNu64 " %" SCNu32 " %" SCNu32 " %" SCNu32,&cursor,&low,&byte,&count)==4) {{
        s=nv_create();assert(s);
        s->r[3]={state};s->r[10]=stream;s->r[1]=0;
        s->pc=0x1b19c;s->imports_left=0;
        uint32_t words[]={{1,low,5}};
        uint32_t bits[]={{0xfedcba98,byte}};
        memcpy(s->memory+{z},&cursor,8);
        memcpy(s->memory+{z}+8,words,sizeof words);
        memcpy(s->memory+{d}+32,bits,sizeof bits);
        s->memory[{z}+128]=(uint8_t)byte;
        for(uint32_t j=0;j<count;++j) {{
            assert(scanf("%" SCNu64,&budget)==1);
            observe(s,budget);
        }}
        free(s->memory);free(s);
    }}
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
        let actual = native::run_fields(&exe, &input, 89);
        assert_eq!(actual.len(), expected.len());
        for (i, (a, b)) in actual.iter().zip(&expected).enumerate() {
            assert_eq!(a, b, "{opt} observation {i}");
        }
    }
}

fn observation(report: &module_ir::Report, budget: usize) -> Vec<u64> {
    let (status, fault) = match report.status {
        Status::Returned(_) => (0, [0; 3]),
        Status::Suspended(Limit::Instructions) => (4, [0; 3]),
        Status::Fault(f) => (
            1,
            [
                f.address,
                f.width,
                if f.access == AccessKind::Read { 1 } else { 2 },
            ],
        ),
        ref other => panic!("unexpected {other:?}"),
    };
    let hash = report
        .state
        .memory
        .iter()
        .fold(0xcbf29ce484222325u64, |h, b| {
            (h ^ u64::from(*b)).wrapping_mul(0x100000001b3)
        });
    let steps = report.state.trace.len();
    let mut row = vec![
        status,
        report.pc,
        hash,
        steps as u64,
        (budget - steps) as u64,
        0,
    ];
    row.extend(fault);
    row.extend_from_slice(&report.state.registers);
    row
}

// For every table slot, run once through the key guard, once through
// that same guard with a pause inside the target, and once with a stale
// initial key/PC pair. A fourth run restores distinct saved values and
// suspends on both sides of the first handler instruction. A signed -8
// count makes the first byte trigger a carry and then an input wait,
// even in the one-bit states.
fn check_state_dispatch(
    m: &module_ir::Module,
    state: u64,
    stream: u64,
    expected: &mut Vec<Vec<u64>>,
    input: &mut String,
) {
    let table = &m.jump_tables[0];
    let t = m.image.memory_offset(table.table, 160).unwrap();
    let d = m.image.memory_offset(state, 65536).unwrap();
    let z = m.image.memory_offset(stream, 160).unwrap();
    let before = expected.len();
    for slot in 0..40 {
        for mode in 0..4 {
            let actual = if mode == 2 { (slot + 1) % 40 } else { slot };
            let target = table.entries[actual].target;
            let mut memory = m.image.memory.clone();
            memory.copy_within(t + actual * 4..t + actual * 4 + 4, t + slot * 4);
            memory[d..d + 65536].fill(0);
            memory[z..z + 160].fill(0);
            memory[d..d + 8].copy_from_slice(&stream.to_le_bytes());
            memory[d + 8] = 11 + slot as u8;
            memory[d + 36..d + 40].copy_from_slice(&(-8i32).to_le_bytes());
            let mut regs = m.initial_registers();
            if mode == 3 {
                for (k, byte) in memory[d + 0xfa24..d + 0xfa90].iter_mut().enumerate() {
                    *byte = (17 * k + slot + 1) as u8;
                }
                for (k, reg) in regs.iter_mut().enumerate().take(48).skip(32) {
                    *reg = 0x1234_5678_0000_0000 + k as u64;
                }
            }
            memory[d + 0xfa64..d + 0xfa68].copy_from_slice(&9u32.to_le_bytes());
            memory[z..z + 8].copy_from_slice(&(stream + 128).to_le_bytes());
            memory[z + 8] = 1;
            memory[z + 12..z + 16].fill(0xff);
            memory[z + 128] = 0xff;
            regs[7] = state;
            let run = |pc, regs: &[u64], ram: &[u8], instructions| {
                m.program
                    .run_from(
                        pc,
                        regs,
                        m.image.memory_base,
                        ram,
                        Limits {
                            instructions,
                            imports: 0,
                        },
                        &mut RejectImports,
                    )
                    .unwrap()
            };
            let budget = 1024;
            let full = run(m.program.entry(), &regs, &memory, budget);
            let pos = full
                .state
                .trace
                .windows(2)
                .position(|p| p == [table.branch, target])
                .unwrap_or_else(|| panic!("missing target {target:#x}, slot {slot}, mode {mode}"));
            assert_eq!(full.status, Status::Returned(0), "slot {slot}, mode {mode}");
            assert_eq!(&full.state.memory[z + 8..z + 16], [0; 8]);
            assert_eq!(full.state.memory[z + 16], 1);
            if mode == 1 || mode == 3 {
                let limit = pos + 2;
                let (paused, slice) = if mode == 3 {
                    let at = run(m.program.entry(), &regs, &memory, pos + 1);
                    assert_eq!(at.status, Status::Suspended(Limit::Instructions));
                    assert_eq!(at.pc, target);
                    expected.push(observation(&at, pos + 1));
                    writeln!(input, "{}", pos + 1).unwrap();
                    (run(at.pc, &at.state.registers, &at.state.memory, 1), 1)
                } else {
                    (run(m.program.entry(), &regs, &memory, limit), limit)
                };
                assert_eq!(paused.status, Status::Suspended(Limit::Instructions));
                assert_eq!(paused.pc, full.state.trace[limit]);
                expected.push(observation(&paused, slice));
                let resumed = run(
                    paused.pc,
                    &paused.state.registers,
                    &paused.state.memory,
                    budget,
                );
                assert_eq!(resumed.status, full.status);
                assert_eq!(resumed.state.registers, full.state.registers);
                assert!(resumed.state.memory == full.state.memory);
                assert_eq!(resumed.state.trace, full.state.trace[limit..]);
                expected.push(observation(&resumed, budget));
                writeln!(input, "{slice}").unwrap();
            } else {
                expected.push(observation(&full, budget));
            }
            writeln!(input, "{budget}").unwrap();
        }
    }
    assert_eq!(expected.len() - before, 280);
}

// Exercise the join at the low counter's wrap, every label in the refill
// loop, and the read before the store of the new bit count. These are guest
// states at an interior PC, not inputs to the original bzip2 C API.
fn check_refill_boundaries(
    m: &module_ir::Module,
    state: u64,
    stream: u64,
    expected: &mut Vec<Vec<u64>>,
    input: &mut String,
) {
    let data = stream + 128;
    let d = m.image.memory_offset(state, 40).unwrap();
    let z = m.image.memory_offset(stream, 129).unwrap();
    for (cursor, low, byte, single_step) in [
        (data, u32::MAX, b'Z', true),
        (state + 36, 2, b'Z', true),
        (data, u32::MAX, b'Z', false),
        (state + 36, 2, b'!', false),
        (u64::MAX, 0, b'Z', false),
    ] {
        let mut regs = m.initial_registers();
        regs[3] = state;
        regs[10] = stream;
        regs[1] = 0;
        let mut ram = m.image.memory.clone();
        ram[z..z + 8].copy_from_slice(&cursor.to_le_bytes());
        for (pos, value) in [
            (z + 8, 1),
            (z + 12, low),
            (z + 16, 5),
            (d + 32, 0xfedcba98),
            (d + 36, byte as u32),
        ] {
            ram[pos..pos + 4].copy_from_slice(&value.to_le_bytes());
        }
        ram[z + 128] = byte;
        let mut pc = 0x1b19c;
        let instructions = if low == u32::MAX { 29 } else { 27 };
        let (count, budget) = if single_step {
            (instructions, 1)
        } else {
            (1, instructions)
        };
        writeln!(input, "{cursor} {low} {byte} {count}").unwrap();
        for _ in 0..count {
            let report = m
                .program
                .run_from(
                    pc,
                    &regs,
                    m.image.memory_base,
                    &ram,
                    Limits {
                        instructions: budget,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            if cursor == u64::MAX {
                assert!(
                    matches!(report.status, Status::Fault(f) if f.access == AccessKind::Read && f.address == cursor && f.width == 1)
                );
            } else {
                assert_eq!(report.status, Status::Suspended(Limit::Instructions));
            }
            writeln!(input, "{budget}").unwrap();
            expected.push(observation(&report, budget));
            pc = report.pc;
            ram = report.state.memory;
            regs = report.state.registers;
        }
        let word = |o| u32::from_le_bytes(ram[o..o + 4].try_into().unwrap());
        if cursor == u64::MAX {
            assert_eq!(pc, 0x1b178);
            assert_eq!((word(d + 32), word(d + 36)), (0xfedcba98, byte as u32));
            assert_eq!((word(z + 8), word(z + 12)), (1, low));
        } else {
            assert_eq!(pc, if byte == b'Z' { 0x1b0e3 } else { 0x1b1b4 });
            assert_eq!((word(d + 32), word(d + 36)), (0xdcba9800 | byte as u32, 0));
            assert_eq!(&ram[z..z + 8], &(cursor + 1).to_le_bytes());
            assert_eq!(
                (word(z + 8), word(z + 12), word(z + 16)),
                (0, low.wrapping_add(1), if low == u32::MAX { 6 } else { 5 })
            );
        }
    }
}
