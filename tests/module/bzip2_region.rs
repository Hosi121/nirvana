//! The read-only interface observes the region's exit PC and every RAM byte.
//! Compare that projection to the original module stopped *before* each exit.
use crate::support::native;
use nirvana::{
    codegen::{module_region, readable::ReadableC},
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

fn decompress() -> module_ir::Module {
    let path = std::env::var_os("NIRVANA_BZIP2_ELF").expect("set NIRVANA_BZIP2_ELF");
    let m = module_ir::lift_elf(
        &std::fs::read(path).unwrap(),
        "BZ2_decompress",
        LinkedOptions::default(),
    )
    .unwrap();
    assert_eq!(m.program.entry(), 0x19bd0);
    m
}

#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn header_slots_stop_at_the_exact_shared_pc_and_preserve_ram() {
    let m = decompress();
    assert!(
        module_region::recover(&m)
            .unwrap_err()
            .contains("source instruction limit")
    );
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
        if slot == 2 {
            assert_eq!(region.boundaries()[&success], "module effect");
            assert_eq!(output.parameters, [Reg(3), Reg(4), Reg(10)]);
        } else {
            assert_eq!(output.parameters, [Reg(3), Reg(10)]);
        }
        assert!(output.structure_evidence.is_some());
        for fact in [
            "At 0x1b144 eax is set to -5 (i32) before 0x1b260.",
            "At 0x1bab8 eax is set to 0 (i32) before 0x1b260.",
            "At 0x1b260 the fallthrough path writes 108 bytes at r[3]+0xfa24..0xfa8f and reaches RET 0x1b33b with eax unchanged.",
        ] {
            assert_eq!(output.code.matches(fact).count(), 1, "{fact}");
        }
        assert!(!output.code.contains("At 0x1ae20 eax"));
        assert!(!output.code.contains("goto "));
        let body = output
            .code
            .split_once("uint64_t nirvana_readable(")
            .unwrap()
            .1;
        assert!(
            body.contains("while (nirvana_signed32(") && body.contains(") <= 7)"),
            "{body}"
        );
        for exit in exits {
            assert!(
                body.contains(&format!("return UINT64_C({exit:#x});")),
                "{body}"
            );
        }
        assert!(
            body.contains("if (consumed_low == 0) {") && !body.contains("continue;"),
            "{body}"
        );
        assert!(
            body.contains("uint32_t input_remaining = read32(")
                && body.contains("uint32_t consumed_high = read32("),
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
        let mut probe = Probe::<256>::new(&m, &region, &output);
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
            let (exit, ram) = probe.record(&regs, memory);
            assert!(exits.contains(&exit));
            if let Some(expected) = expected_pc {
                assert_eq!(exit, *expected);
            }
            if index < 256 {
                assert_eq!(ram, after_byte(*memory, slot), "slot {slot} byte {index}");
            }
        }
        total += probe.check(slot);
    }
    assert_eq!(total, 1752);
}

// Drive every parameter using its original register index. Each packet
// compares an instruction prefix, a region execution and two C executions.
struct Probe<'a, const N: usize> {
    base: u64,
    m: &'a module_ir::Module,
    region: &'a module_region::Region,
    output: &'a ReadableC,
    packets: Vec<u8>,
    count: usize,
}

impl<'a, const N: usize> Probe<'a, N> {
    fn new(
        m: &'a module_ir::Module,
        region: &'a module_region::Region,
        output: &'a ReadableC,
    ) -> Self {
        assert!(!output.parameters.is_empty());
        Self {
            base: BASE,
            m,
            region,
            output,
            packets: vec![],
            count: 0,
        }
    }

    fn record(&mut self, regs: &[u64], memory: &[u8; N]) -> (u64, Vec<u8>) {
        let p = self.region.program();
        let entry = p.cfg().block(p.cfg().entry()).start;
        let mut inputs = regs.to_vec();
        inputs.resize(p.register_count(), 0);
        let view = p
            .execute_with_memory(&inputs, self.base, memory, 4096)
            .unwrap();
        let (&exit, trace) = view.trace.split_last().unwrap();
        assert!(self.region.boundaries().contains_key(&exit));
        assert_eq!(view.value, exit);
        let observed = self
            .m
            .program
            .run_from(
                entry,
                regs,
                self.base,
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
        assert!(observed.state.memory == view.memory);
        for reg in &self.output.parameters {
            self.packets.extend_from_slice(&regs[reg.0].to_le_bytes());
        }
        self.packets.extend_from_slice(memory);
        self.packets.extend_from_slice(&exit.to_le_bytes());
        self.packets.extend_from_slice(&observed.state.memory);
        self.count += 1;
        (exit, observed.state.memory)
    }
    fn check(self, slot: u64) -> usize {
        let scratch = native::Scratch::new();
        let source = scratch.0.join("slot.c");
        let binary = scratch.0.join("slot");
        let params = self.output.parameters.len();
        let args = (0..params)
            .map(|i| format!("args[{i}]"))
            .collect::<Vec<_>>()
            .join(", ");
        let base = self.base;
        let harness = format!(
            r#"
#include <assert.h>
#include <stdio.h>
#include <string.h>
int main(void) {{
    uint64_t args[{params}], pc;
    uint8_t memory[{N}], expected[{N}];
    for (unsigned i=0; i<{}; ++i) {{
        assert(fread(args, sizeof(args), 1, stdin)==1);
        assert(fread(memory, sizeof(memory), 1, stdin)==1);
        assert(fread(&pc, sizeof(pc), 1, stdin)==1);
        assert(fread(expected, sizeof(expected), 1, stdin)==1);
        uint64_t result = nirvana_readable({args}, memory, UINT64_C({base}), sizeof(memory));
        assert(result == pc);
        assert(!memcmp(memory, expected, sizeof(memory)));
    }}
    assert(getchar()==EOF);
}}
"#,
            self.count
        );
        std::fs::write(&source, self.output.code.clone() + &harness).unwrap();
        for opt in ["-O0", "-O2"] {
            native::compile_c(
                &source,
                &binary,
                &[opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"],
            );
            let result = native::run_output_bytes(
                &binary,
                Some(&self.packets),
                std::time::Duration::from_secs(5),
            );
            assert!(
                result.status.success(),
                "slot {slot}, {opt}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
        self.count * 2
    }
}

#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn slot16_compares_the_assembled_position_to_a_wrapping_signed_limit() {
    let m = decompress();
    let region = module_region::recover_slot(&m, 16).unwrap();
    let output = region.emit().unwrap();
    assert_eq!(output.parameters, [Reg(3)]);
    assert!(
        output
            .code
            .contains("At 0x1ae20 eax is set to -4 (i32) before 0x1b260.")
    );
    let body = output
        .code
        .split_once("uint64_t nirvana_readable(")
        .unwrap()
        .1;
    assert!(
        body.contains(" <= nirvana_signed32(")
            && body.contains(" * 100000 + 10)")
            && !body.contains(" >> 31"),
        "{body}"
    );
    let mut probe = Probe::<256>::new(&m, &region, &output);
    let mut regs = m.initial_registers();
    regs[3] = BASE + STATE as u64;
    // Consume a byte already in the bit buffer. The upper 24 position
    // bits come from the state field, including the eventual sign bit.
    for size in [
        0u32,
        1,
        9,
        21_474,
        21_475,
        42_949,
        42_950,
        0x80000000,
        u32::MAX,
    ] {
        let limit = size.wrapping_mul(100_000).wrapping_add(10);
        for position in [
            0,
            1,
            limit.wrapping_sub(1),
            limit,
            limit.wrapping_add(1),
            0x7fffffff,
            0x80000000,
            u32::MAX,
        ] {
            let mut memory = [0x55; 256];
            for (offset, value) in [
                (32, position & 255),
                (36, 8),
                (40, size),
                (56, position >> 8),
            ] {
                memory[STATE + offset..STATE + offset + 4].copy_from_slice(&value.to_le_bytes());
            }
            let (exit, observed) = probe.record(&regs, &memory);
            let ok = (position as i32) >= 0 && (position as i32) <= (limit as i32);
            assert_eq!(
                exit,
                if ok { 0x1a609 } else { 0x1ae20 },
                "{position:#x}, {limit:#x}"
            );
            memory[STATE + 8..STATE + 12].copy_from_slice(&27u32.to_le_bytes());
            memory[STATE + 36..STATE + 40].fill(0);
            memory[STATE + 56..STATE + 60].copy_from_slice(&position.to_le_bytes());
            assert_eq!(observed, memory);
        }
    }
    assert_eq!(probe.check(16), 144);
}

// Slots 17, 18 and 21 load the live bit count and recover the current
// index from XMM0. The high 96 bits must not affect MOVD's integer output.
#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn vector_index_slots_unpack_bitmaps_and_selector_runs() {
    const SP: usize = 0x7000;
    const Z: usize = 0x7800;
    const BYTES: usize = 0x7900;
    let m = decompress();
    let mut total = 0;
    for (slot, entry, state) in [(17, 0x1b1c0, 28_u32), (18, 0x1a6e0, 29), (21, 0x1b1d0, 32)] {
        let region = module_region::recover_slot(&m, slot).unwrap();
        let cfg = region.program().cfg();
        assert_eq!(cfg.block(cfg.entry()).start, entry);
        let output = region.emit().unwrap();
        assert!(
            output.parameters.contains(&Reg(32)),
            "slot {slot}: {:?}",
            output.parameters
        );
        assert!(!output.parameters.contains(&Reg(33)));
        assert!(
            output.code.contains("for (;;)") || output.code.contains("while ("),
            "slot {slot}"
        );
        assert!(
            !output.code.contains("goto "),
            "slot {slot}: {}",
            output
                .code
                .split_once("uint64_t nirvana_readable(")
                .unwrap()
                .1
        );
        let body = output
            .code
            .split_once("uint64_t nirvana_readable(")
            .unwrap()
            .1;
        assert!(
            body.contains("while (nirvana_signed32(") && body.contains(" <= 0)"),
            "slot {slot}: {body}"
        );
        assert!(
            !body.contains(" >> 31") && !body.contains("0x80000000"),
            "slot {slot}: {body}"
        );
        let mut probe = Probe::<32768>::new(&m, &region, &output);
        let mut exits = std::collections::BTreeSet::new();
        for index in [0_u32, 1, 7, 15] {
            for (bits, available, byte) in [
                (0u32, 0u32, 0u8),
                (0, 1, 0x00),
                (0, 1, 0xff),
                (0, 2, 0xa5),
                (1, 1, 0x80),
                (8, 0, 0xff),
                (16, 0, 0xff),
                (u32::MAX, 2, 0x55),
                (0x8000_0000, 1, 0x55),
            ] {
                let mut regs = m.initial_registers();
                regs[3] = BASE + STATE as u64;
                regs[4] = BASE + SP as u64;
                regs[12] = 6;
                regs[14] = u64::from(index) + 1;
                regs[32] = 0xffff_8888_0000_0000 | u64::from(index);
                regs[33] = u64::MAX;
                let mut ram = [0u8; 32768];
                ram[STATE..STATE + 8].copy_from_slice(&(BASE + Z as u64).to_le_bytes());
                ram[STATE + 32..STATE + 36].copy_from_slice(&0x1357_9bdf_u32.to_le_bytes());
                ram[STATE + 36..STATE + 40].copy_from_slice(&bits.to_le_bytes());
                ram[Z..Z + 8].copy_from_slice(&(BASE + BYTES as u64).to_le_bytes());
                ram[Z + 8..Z + 12].copy_from_slice(&available.to_le_bytes());
                ram[Z + 12..Z + 20].fill(255);
                ram[BYTES..BYTES + 2].copy_from_slice(&[byte, 0x3c]);
                let (exit, memory) = probe.record(&regs, &ram);
                exits.insert(exit);
                assert_eq!(
                    memory[STATE + 8..STATE + 12],
                    state.to_le_bytes(),
                    "slot {slot}"
                );
                if bits == 0 && available == 2 && byte == 0xa5 {
                    let offset = match slot {
                        17 => STATE + 0xd7c,
                        18 => STATE + 0xc7c + 16 * index as usize,
                        21 => {
                            assert_eq!(memory[STATE + 0x651e + index as usize], 1);
                            continue;
                        }
                        _ => unreachable!(),
                    };
                    let first = if slot == 17 { index as usize } else { 0 };
                    let expected: Vec<u8> = (0..16 - first)
                        .map(|n| ((0xa53c_u16 >> (15 - n)) & 1) as u8)
                        .collect();
                    assert_eq!(&memory[offset + first..offset + 16], expected);
                }
            }
        }
        assert!(exits.len() >= 2, "slot {slot}: {exits:x?}");
        total += probe.check(slot);
    }
    assert_eq!(total, 216);
}

#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn every_slot_reaches_each_listed_boundary_with_the_same_memory() {
    // The optional diagnostics branch in slot 8 reads one absolute address.
    // Use a low guest range containing it as well as the synthetic records.
    const START: u64 = 0x24000;
    const SP: usize = 0xf000;
    const Z: usize = 0xf400;
    const DATA_START: usize = 0xf600;
    let m = decompress();
    let [table] = m.jump_tables.as_slice() else {
        panic!("expected one table")
    };
    assert_eq!(table.entries.len(), 40);
    let mut total = 0;
    let mut covered = 0;
    for (slot, item) in table.entries.iter().enumerate() {
        let slot = slot as u64;
        let region = module_region::recover_slot(&m, slot).unwrap();
        let p = region.program();
        assert_eq!(p.cfg().block(p.cfg().entry()).start, item.target);
        let mut output = region.emit().unwrap();
        let body = output
            .code
            .split_once("uint64_t nirvana_readable(")
            .unwrap()
            .1;
        for operation in [
            "read32(bit_state + 36)",
            "write32(bit_state + 36, buffered_bits)",
            "input_remaining = read32(input_stream + 8)",
            "input_cursor = read64(input_stream)",
            "bit_buffer = read32(bit_state + 32)",
            "input_byte = read8(input_cursor)",
            "write32(bit_state + 32, input_byte |",
            "write32(consumed_low_addr, consumed_low)",
            "consumed_high = read32(consumed_high_addr)",
        ] {
            assert!(
                body.contains(operation),
                "slot {slot}, missing {operation}\n{body}"
            );
        }
        if let Some(dir) = std::env::var_os("NIRVANA_BZIP2_REGION_REPLAY") {
            // Only use trusted, unedited snapshots. Check the parameter
            // order, entry and every boundary before reusing the harness.
            let old =
                std::fs::read_to_string(std::path::Path::new(&dir).join(format!("s{slot}.c")))
                    .unwrap();
            let registers = old
                .lines()
                .filter_map(|line| {
                    line.split_once(": input machine register ")?
                        .1
                        .strip_suffix(" */")?
                        .parse()
                        .ok()
                        .map(Reg)
                })
                .collect::<Vec<_>>();
            assert_eq!(registers, output.parameters, "slot {slot}");
            let boundary = |source: &str| {
                source
                    .lines()
                    .filter(|l| l.contains("Stop before") || l.contains("Start at"))
                    .map(String::from)
                    .collect::<Vec<_>>()
            };
            assert_eq!(boundary(&old), boundary(&output.code), "slot {slot}");
            output.code = old;
        }
        let mut probe = Probe::<65536>::new(&m, &region, &output);
        probe.base = START;
        let mut exits = std::collections::BTreeSet::new();
        // Initial bytes that distinguish this state from its error path.
        let marker = match slot {
            0..=8 => b"Zh11AY&SY"[slot as usize],
            19 => 0x60,
            31..=35 => b"rE8P\x90"[(slot - 31) as usize],
            _ => 0xa5,
        };
        for (bits, n, byte, alternate) in [
            (0u32, 0u32, 0u8, false),
            (0, 1, 255, false),
            (0, 2, 0, false),
            (0, 2, marker, false),
            (0, 2, if slot == 3 { 23 } else { marker }, true),
            (16, 0, 0, true),
            (u32::MAX, 2, 0x8f, false),
            (7, 1, 0xff, true),
        ] {
            let mut regs = m.initial_registers();
            regs[3] = START + STATE as u64;
            regs[4] = START + SP as u64;
            regs[5] = 9;
            regs[9] = 0xf0f0;
            regs[10] = START + Z as u64;
            regs[11] = 0xabcdef;
            regs[12] = 6;
            regs[13] = 0x55;
            regs[14] = u64::from(!alternate);
            regs[32] = 0xabcd_1234_0000_0000;
            regs[38] = 1;
            let mut ram = [0u8; 65536];
            ram[STATE..STATE + 8].copy_from_slice(&(START + Z as u64).to_le_bytes());
            ram[STATE + 32..STATE + 36].copy_from_slice(&0x1357_9bdf_u32.to_le_bytes());
            ram[STATE + 36..STATE + 40].copy_from_slice(&bits.to_le_bytes());
            ram[STATE + 40] = 1;
            if alternate {
                ram[STATE + 52] = 2;
                ram[STATE + 58] = 0x80;
            }
            ram[Z..Z + 8].copy_from_slice(&(START + DATA_START as u64).to_le_bytes());
            ram[Z + 8..Z + 12].copy_from_slice(&n.to_le_bytes());
            if !alternate {
                ram[Z + 12..Z + 20].fill(255);
            }
            ram[DATA_START..DATA_START + 2]
                .copy_from_slice(&[byte, if byte == 0 { 0 } else { 0x3c }]);
            let (exit, _) = probe.record(&regs, &ram);
            exits.insert(exit);
        }
        assert_eq!(
            exits,
            region.boundaries().keys().copied().collect(),
            "slot {slot}"
        );
        covered += exits.len();
        total += probe.check(slot);
    }
    assert_eq!(covered, 101);
    assert_eq!(total, 640);
}
