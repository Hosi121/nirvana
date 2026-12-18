//! The read-only interface observes the region's exit PC and every RAM byte.
//! Compare that projection to the original module stopped *before* each exit.
use crate::support::native;
use nirvana::{
    codegen::module_region,
    ir::Reg,
    linked_elf::LinkedOptions,
    module_ir::{self, Limit, Limits, RejectImports, Status},
};

const BASE: u64 = 0x1_0000_0000;
const STATE: usize = 16;
const STREAM: usize = 128;
const DATA: usize = 192;
const STACK: usize = 40;

fn input(bits: u32, available: u32, byte: u8, cursor: usize, stream: usize, low: u32) -> [u8; 256] {
    let mut memory = [0x55; 256];
    for (offset, value) in [
        (STATE + 32, 0x5361_685a_u32),
        (STATE + 36, bits),
        (stream + 8, available),
        (stream + 12, low),
        (stream + 16, u32::MAX),
    ] {
        memory[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    memory[stream..stream + 8].copy_from_slice(&(BASE + cursor as u64).to_le_bytes());
    memory[DATA..DATA + 2].copy_from_slice(&[byte, b'Z']);
    memory
}

// Independent full-memory expectation for a fresh, disjoint one-byte
// stream. The low/high counters form a wrapping little-endian u64.
fn after_byte(mut memory: [u8; 256], slot: u64) -> [u8; 256] {
    let byte = memory[DATA];
    let state = 11 + slot as u32;
    memory[STATE + 8..STATE + 12].copy_from_slice(&state.to_le_bytes());
    memory.copy_within(STATE + 32..STATE + 35, STATE + 33);
    memory[STATE + 32] = byte;
    memory[STREAM..STREAM + 8].copy_from_slice(&(BASE + DATA as u64 + 1).to_le_bytes());
    memory[STREAM + 8..STREAM + 12].fill(0);
    let count = &mut memory[STREAM + 12..STREAM + 20];
    let total = u64::from_le_bytes(count[..].try_into().unwrap());
    count.copy_from_slice(&total.wrapping_add(1).to_le_bytes());
    if slot == 2 {
        let size = if (b'1'..=b'9').contains(&byte) {
            memory[STACK + 48..STACK + 56].copy_from_slice(&(BASE + STREAM as u64).to_le_bytes());
            byte - b'0'
        } else {
            byte
        };
        memory[STATE + 40..STATE + 44].copy_from_slice(&u32::from(size).to_le_bytes());
    }
    memory
}

#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn header_slots_stop_at_the_exact_shared_pc_and_preserve_ram() {
    let path = std::env::var_os("NIRVANA_BZIP2_ELF").expect("set NIRVANA_BZIP2_ELF");
    let m = module_ir::lift_elf(
        &std::fs::read(path).unwrap(),
        "BZ2_decompress",
        LinkedOptions::default(),
    )
    .unwrap();
    assert_eq!(m.program.entry(), 0x19bd0);
    assert!(
        module_region::recover(&m)
            .unwrap_err()
            .contains("source instruction limit")
    );
    let scratch = native::Scratch::new();
    let source = scratch.0.join("slot.c");
    let binary = scratch.0.join("slot");
    let mut total = 0;
    for (slot, entry, wanted, success) in [
        (0, 0x1b150, b'Z', 0x1b0e3),
        (1, 0x1b0e0, b'h', 0x1b6a3),
        (2, 0x1b6a0, b'1', 0x1b728),
    ] {
        let region = module_region::recover_slot(&m, slot).unwrap();
        let p = region.program();
        assert_eq!(p.cfg().block(p.cfg().entry()).start, entry);
        let exits = [0x1bab8, 0x1b144, success];
        assert_eq!(region.boundaries().len(), 3);
        assert!(exits.iter().all(|pc| region.boundaries().contains_key(pc)));
        let output = region.emit().unwrap();
        let stack = if slot == 2 {
            assert_eq!(region.boundaries()[&success], "module effect");
            assert_eq!(output.parameters, [Reg(3), Reg(4), Reg(10)]);
            format!("UINT64_C({}), ", BASE + STACK as u64)
        } else {
            assert_eq!(output.parameters, [Reg(3), Reg(10)]);
            String::new()
        };
        assert!(output.structure_evidence.is_some());
        assert!(!output.code.contains("goto "));
        let body = output
            .code
            .split_once("uint64_t nirvana_readable(")
            .unwrap()
            .1;
        assert!(
            body.contains("if (nirvana_signed32(") && body.contains(") > 7)"),
            "{body}"
        );
        if slot == 2 {
            assert!(
                body.contains(" < '1' || ") && body.contains(" > '9')"),
                "{body}"
            );
        } else {
            assert!(
                body.contains(&format!(" != '{}')", wanted as char)),
                "{body}"
            );
        }
        let mut packets = Vec::new();
        let mut cases = Vec::new();
        for byte in 0..=255 {
            cases.push((
                STREAM,
                input(
                    0,
                    1,
                    byte,
                    DATA,
                    STREAM,
                    if byte & 1 == 0 { u32::MAX } else { 7 },
                ),
                Some(
                    if byte == wanted || (slot == 2 && (b'1'..=b'9').contains(&byte)) {
                        success
                    } else {
                        0x1b144
                    },
                ),
            ));
        }
        for bits in [
            0,
            7,
            8,
            9,
            31,
            32,
            40,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_fff8,
            u32::MAX,
        ] {
            for n in [0, 1, 2] {
                let expected = (n == 0 && (bits as i32) <= 7).then_some(0x1bab8);
                cases.push((
                    STREAM,
                    input(bits, n, wanted, DATA, STREAM, u32::MAX),
                    expected,
                ));
            }
        }
        // Read a byte inside a state field. Then overlap the stream's
        // remaining/total words with the buffer and the bit count.
        for (cursor, stream) in [
            (STATE + 36, STREAM),
            (STATE + 8, STREAM),
            (DATA, STATE + 24),
        ] {
            cases.push((stream, input(0, 1, wanted, cursor, stream, 0), None));
        }
        for (index, (stream, memory, expected_pc)) in cases.iter().enumerate() {
            let mut regs = m.initial_registers();
            regs[3] = BASE + STATE as u64;
            regs[4] = BASE + STACK as u64;
            regs[10] = BASE + *stream as u64;
            let mut inputs = regs.clone();
            inputs.resize(p.register_count(), 0);
            let view = p.execute_with_memory(&inputs, BASE, memory, 128).unwrap();
            let (&exit, trace) = view.trace.split_last().unwrap();
            assert!(exits.contains(&exit));
            assert_eq!(view.value, exit);
            if let Some(expected) = expected_pc {
                assert_eq!(exit, *expected);
            }
            let observed = m
                .program
                .run_from(
                    entry,
                    &regs,
                    BASE,
                    memory,
                    Limits {
                        instructions: trace.len(),
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            assert_eq!(observed.status, Status::Suspended(Limit::Instructions));
            assert_eq!(observed.pc, exit);
            assert_eq!(observed.state.trace, trace);
            assert_eq!(observed.state.memory, view.memory);
            if index < 256 {
                assert_eq!(
                    observed.state.memory,
                    after_byte(*memory, slot),
                    "slot {slot} byte {index}"
                );
            }
            packets.extend_from_slice(&regs[10].to_le_bytes());
            packets.extend_from_slice(memory);
            packets.extend_from_slice(&exit.to_le_bytes());
            packets.extend_from_slice(&observed.state.memory);
        }
        let harness = format!(
            r#"
#include <assert.h>
#include <stdio.h>
#include <string.h>
int main(void) {{
    uint64_t stream, pc;
    uint8_t memory[256], expected[256];
    for (unsigned i=0; i<{}; ++i) {{
        assert(fread(&stream, sizeof(stream), 1, stdin)==1);
        assert(fread(memory, sizeof(memory), 1, stdin)==1);
        assert(fread(&pc, sizeof(pc), 1, stdin)==1);
        assert(fread(expected, sizeof(expected), 1, stdin)==1);
        uint64_t result = nirvana_readable(UINT64_C({}), {stack}stream, memory, UINT64_C({BASE}), sizeof(memory));
        assert(result == pc);
        assert(!memcmp(memory, expected, sizeof(memory)));
    }}
    assert(getchar()==EOF);
}}
"#,
            cases.len(),
            BASE + STATE as u64
        );
        std::fs::write(&source, output.code + &harness).unwrap();
        for opt in ["-O0", "-O2"] {
            native::compile_c(
                &source,
                &binary,
                &[opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"],
            );
            let result = native::run_output_bytes(
                &binary,
                Some(&packets),
                std::time::Duration::from_secs(5),
            );
            assert!(
                result.status.success(),
                "slot {slot}, {opt}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
            total += cases.len();
        }
    }
    assert_eq!(total, 1752);
}
