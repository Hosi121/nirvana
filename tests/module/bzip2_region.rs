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

// Only select snapshots from a trusted local generator. Compare the
// observation contract, register order and boundaries before compiling.
fn replay(output: &mut ReadableC, dir: &std::ffi::OsStr, filename: &str) {
    let old = std::fs::read_to_string(std::path::Path::new(dir).join(filename)).unwrap();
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
    assert_eq!(registers, output.parameters, "{filename}");
    let contract = |source: &str| {
        source
            .lines()
            .filter(|l| {
                l.starts_with("/* Entry-only region.")
                    || l.contains("Start at")
                    || l.contains("Stop before")
                    || l.contains("Initial table")
                    || l.contains("ordered runs.")
            })
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    assert_eq!(contract(&old), contract(&output.code), "{filename}");
    output.code = old;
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
            "write32(bit_state + 32, ((uint64_t)bit_buffer << 8) | input_byte);",
            "write32(consumed_low_addr, consumed_low)",
            "consumed_high = read32(consumed_high_addr)",
        ] {
            assert!(
                body.contains(operation),
                "slot {slot}, missing {operation}\n{body}"
            );
        }
        if let Some(dir) = std::env::var_os("NIRVANA_BZIP2_REGION_REPLAY") {
            replay(&mut output, &dir, &format!("s{slot}.c"));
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

struct EntryCase {
    registers: Vec<u64>,
    before: Vec<u8>,
    pc: u64,
    ret: Option<u64>,
    after: Vec<u8>,
}

fn entry_case(
    m: &module_ir::Module,
    region: &module_region::Region,
    registers: &[u64],
    memory: Vec<u8>,
) -> EntryCase {
    let program = region.program();
    let mut input = registers.to_vec();
    input.resize(program.register_count(), 0);
    let base = m.image.memory_base;
    let view = program
        .execute_with_memory(&input, base, &memory, 8192)
        .unwrap_or_else(|error| {
            let report = m
                .program
                .run_from(
                    m.program.entry(),
                    registers,
                    base,
                    &memory,
                    Limits {
                        instructions: 8192,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            let state = m.image.memory_offset(registers[7] + 8, 4).unwrap();
            panic!(
                "state {}, region {error:?}, module {:?} at {:#x}",
                memory[state], report.status, report.pc
            )
        });
    let (&last, prefix) = view.trace.split_last().unwrap();
    let entry = m.program.entry();
    let root = m
        .program
        .functions()
        .iter()
        .find(|f| f.address == entry)
        .unwrap();
    let end = entry + root.size;
    if last < end {
        assert!(region.boundaries().contains_key(&last));
        assert_eq!(view.value, last);
    }
    // Table tests have no guest instruction. Expand straight runs before
    // comparing the *entire* observed prefix to the original module.
    let mut trace = Vec::new();
    for &pc in prefix.iter().filter(|&&pc| pc < end) {
        if let Some(run) = region.runs().get(&pc) {
            trace.extend_from_slice(run);
        } else {
            trace.push(pc);
        }
    }
    let observed = m
        .program
        .run_from(
            entry,
            registers,
            base,
            &memory,
            Limits {
                instructions: trace.len(),
                imports: 0,
            },
            &mut RejectImports,
        )
        .unwrap();
    assert_eq!(observed.status, Status::Suspended(Limit::Instructions));
    assert_eq!(observed.pc, view.value);
    assert_eq!(observed.state.trace, trace);
    assert!(observed.state.memory == view.memory);
    assert_eq!(
        &view.registers[..registers.len()],
        &observed.state.registers
    );
    let ret =
        (region.boundaries().get(&last) == Some(&"RET")).then_some(observed.state.registers[0]);
    EntryCase {
        registers: registers.to_owned(),
        before: memory,
        pc: observed.pc,
        ret,
        after: observed.state.memory,
    }
}

fn compare_root_c(output: &ReadableC, cases: &[EntryCase], base: u64, with_result: bool) -> usize {
    let scratch = native::Scratch::new();
    let source = scratch.0.join("root.c");
    let binary = scratch.0.join("root");
    let params = output.parameters.len();
    let args = (0..params)
        .map(|n| format!("args[{n}]"))
        .collect::<Vec<_>>()
        .join(", ");
    let memory_size = cases[0].before.len();
    let call = format!("nirvana_readable({args},memory,UINT64_C({base}),sizeof(memory))");
    let check = if with_result {
        format!(
            "struct nirvana_result r={call}; assert(r.pc==pc && (uint64_t)r.returned==returned); if(returned) assert(r.rax==rax);"
        )
    } else {
        format!("assert({call}==pc);")
    };
    let harness = format!(
        r#"
#include <assert.h>
#include <stdio.h>
#include <string.h>
static uint8_t memory[{memory_size}], expected[{memory_size}];
int main(void) {{
    uint64_t args[{params}],pc,returned,rax;
    for (unsigned i=0; i<{}; ++i) {{
        assert(fread(args,sizeof(args),1,stdin)==1);
        assert(fread(memory,sizeof(memory),1,stdin)==1);
        assert(fread(&pc,sizeof(pc),1,stdin)==1);
        assert(fread(&returned,sizeof(returned),1,stdin)==1);
        assert(fread(&rax,sizeof(rax),1,stdin)==1);
        assert(fread(expected,sizeof(expected),1,stdin)==1);
        {check}
        assert(!memcmp(memory, expected, sizeof(memory)));
    }}
    assert(getchar()==EOF);
}}
"#,
        cases.len()
    );
    std::fs::write(&source, output.code.clone() + &harness).unwrap();
    let mut packets = Vec::new();
    for c in cases {
        for r in &output.parameters {
            packets.extend_from_slice(&c.registers[r.0].to_le_bytes());
        }
        packets.extend_from_slice(&c.before);
        for x in [c.pc, u64::from(c.ret.is_some()), c.ret.unwrap_or_default()] {
            packets.extend_from_slice(&x.to_le_bytes());
        }
        packets.extend_from_slice(&c.after);
    }
    for opt in ["-O0", "-O2"] {
        native::compile_c(
            &source,
            &binary,
            &[opt, "-fsanitize=undefined", "-fno-sanitize-recover=all"],
        );
        let result =
            native::run_output_bytes(&binary, Some(&packets), std::time::Duration::from_secs(10));
        assert!(
            result.status.success(),
            "entry results {with_result} {opt}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    2 * cases.len()
}

#[test]
#[ignore = "requires pinned bzip2 ELF; see docs/evaluation.md"]
fn entry_projection_reaches_all_states_and_observes_actual_targets_and_ram() {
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
    let r = module_region::recover(&m).unwrap();
    let t = &m.jump_tables[0];
    assert_eq!(t.branch, 0x19cf1);
    assert_eq!(r.guards()[&t.branch].len(), 40);
    assert_eq!(r.boundaries().len(), 12);
    assert_eq!(r.boundaries()[&0x1b33b], "RET");
    assert_eq!(r.runs().len(), 331);
    assert_eq!(r.runs().values().map(Vec::len).sum::<usize>(), 1661);
    assert_eq!(r.program().instructions().len(), 930);
    let state = m.image.stack_pointer - 0x18000;
    let stream = state + 0x10000;
    let data = stream + 128;
    let d = m.image.memory_offset(state, 65536).unwrap();
    let z = m.image.memory_offset(stream, 160).unwrap();
    let table = m.image.memory_offset(t.table, 160).unwrap();
    let mut registers = m.initial_registers();
    registers[7] = state;
    let input = |number: u32, bytes: &[u8]| {
        let mut mem = m.image.memory.clone();
        mem[d..d + 65536].fill(0);
        mem[z..z + 160].fill(0);
        mem[d..d + 8].copy_from_slice(&stream.to_le_bytes());
        mem[d + 8..d + 12].copy_from_slice(&number.to_le_bytes());
        // The variable-length states restore the required bit count in
        // EBP. Asking for zero bits would consume a code immediately and
        // follow the uninitialized Huffman table instead of waiting.
        mem[d + 0xfa64..d + 0xfa68].copy_from_slice(&9u32.to_le_bytes());
        mem[z..z + 8].copy_from_slice(&data.to_le_bytes());
        mem[z + 8..z + 12].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
        mem[z + 128..z + 128 + bytes.len()].copy_from_slice(bytes);
        mem
    };
    let mut cases = Vec::new();
    for n in 10..=50 {
        let c = entry_case(&m, &r, &registers, input(n, &[]));
        assert_eq!(c.ret, Some(0), "state {n}");
        cases.push(c);
    }
    // Reach a successful refill at every state and force the total byte
    // counter to carry. With an initial signed count of -8 every path
    // must also revisit the same test and take the no-input edge.
    for n in 10..=50 {
        for bits in [0i32, -8] {
            let mut mem = input(n, &[0xff]);
            mem[d + 32..d + 36].copy_from_slice(&0xdead_beefu32.to_le_bytes());
            mem[d + 36..d + 40].copy_from_slice(&bits.to_le_bytes());
            mem[z + 12..z + 16].fill(0xff);
            mem[z + 16..z + 20].copy_from_slice(&9u32.to_le_bytes());
            if matches!(n, 37 | 39 | 41) {
                // The next bit finishes a code longer than the permitted
                // maximum. Return data error before accessing the table.
                mem[d + 0xfa64..d + 0xfa68].copy_from_slice(&21u32.to_le_bytes());
            }
            let c = entry_case(&m, &r, &registers, mem);
            assert_eq!(&c.after[z..z + 8], (data + 1).to_le_bytes(), "state {n}");
            assert_eq!(&c.after[z + 8..z + 16], [0; 8]);
            assert_eq!(&c.after[z + 16..z + 20], 10u32.to_le_bytes());
            assert_eq!(&c.after[d + 32..d + 36], 0xadbe_efffu32.to_le_bytes());
            if bits < 0 {
                assert_eq!(c.ret, Some(0));
                assert_eq!(&c.after[d + 8..d + 12], n.to_le_bytes());
                assert_eq!(&c.after[d + 36..d + 40], [0; 4]);
            }
            cases.push(c);
        }
    }
    // Make the stream account fields, remaining count or cursor overlap
    // the packed word. Legal guest aliases expose reordered helper stores.
    for offset in [20, 24, 32] {
        let mut mem = input(11, &[0xff]);
        mem[d + 32..d + 36].fill(0xff);
        mem[d..d + 8].copy_from_slice(&(state + offset as u64).to_le_bytes());
        mem[d + offset..d + offset + 8].copy_from_slice(&data.to_le_bytes());
        mem[d + offset + 8..d + offset + 12].copy_from_slice(&1u32.to_le_bytes());
        let c = entry_case(&m, &r, &registers, mem);
        assert_eq!(
            &c.after[d + offset..d + offset + 8],
            (data + 1).to_le_bytes()
        );
        assert_eq!(&c.after[d + offset + 8..d + offset + 12], [0; 4]);
        cases.push(c);
    }
    // Point the stream at the state itself. Advancing the cursor changes
    // the pointer used by the next iteration. At state + 1 the remaining
    // count is zero, while the old stream still has bytes available.
    for n in [11, 14] {
        let mut mem = input(n, &[]);
        mem[d..d + 8].copy_from_slice(&state.to_le_bytes());
        mem[d + 12..d + 16].copy_from_slice(&255u32.to_le_bytes());
        mem[d + 36..d + 40].copy_from_slice(&(-8i32).to_le_bytes());
        let c = entry_case(&m, &r, &registers, mem);
        let used: u32 = if n == 11 { 2 } else { 1 };
        assert_eq!(&c.after[d..d + 8], (state + u64::from(used)).to_le_bytes());
        assert_eq!(&c.after[d + 8..d + 12], (n - used).to_le_bytes());
        assert_eq!(&c.after[d + 12..d + 16], (255 + used).to_le_bytes());
        if n == 14 {
            assert_eq!(c.ret, Some(0));
        }
        cases.push(c);
    }
    // Zero width skips the refill, reaching an unset code table. The
    // projected IR must still check the failing read in sequence. Readable
    // C aborts on invalid accesses, so test the two interpreters here.
    for n in [36, 38, 40] {
        let mut mem = input(n, &[]);
        mem[d + 0xfa64..d + 0xfa68].fill(0);
        let base = m.image.memory_base;
        let original = m
            .program
            .run_from(
                m.program.entry(),
                &registers,
                base,
                &mem,
                Limits {
                    instructions: 8192,
                    imports: 0,
                },
                &mut RejectImports,
            )
            .unwrap();
        let expected = module_ir::Fault {
            address: 0,
            width: 4,
            access: nirvana::ir::AccessKind::Read,
        };
        assert_eq!(original.status, Status::Fault(expected), "state {n}");
        let mut args = registers.clone();
        args.resize(r.program().register_count(), 0);
        let view = r
            .program()
            .run_with_memory(&args, base, &mem, 8192)
            .unwrap();
        let nirvana::ir::RunStatus::Fault(f) = view.status else {
            panic!("state {n}: {:?}", view.status);
        };
        assert_eq!(module_ir::Fault::from(f), expected);
        let pc = view.state.instruction.unwrap();
        assert!(
            pc == original.pc
                || r.runs()
                    .get(&pc)
                    .is_some_and(|run| run.contains(&original.pc))
        );
        assert_eq!(
            &view.state.registers[..registers.len()],
            &original.state.registers
        );
        assert!(view.state.memory == original.state.memory);
    }
    for n in [0, 9, 51, u32::MAX] {
        let c = entry_case(&m, &r, &registers, input(n, &[]));
        assert_eq!(c.ret, None);
        cases.push(c);
    }
    for bytes in [
        b"B" as &[u8],
        b"BZ",
        b"BZh",
        b"BZh!",
        b"BZh0",
        b"BZh1",
        b"BZh9",
        b"BZh:",
        b"bad",
        b"BB",
        b"BZx",
    ] {
        let mut mem = input(10, bytes);
        mem[d + 0xfa24..d + 0xfa90].fill(0xa5);
        mem[z + 12..z + 16].fill(0xff);
        let c = entry_case(&m, &r, &registers, mem);
        let expected = match bytes {
            b"B" | b"BZ" | b"BZh" => Some(0),
            b"BZh1" | b"BZh9" => None, // stop before the allocator
            _ => Some(u64::from((-5i32) as u32)),
        };
        assert_eq!(c.ret, expected, "{bytes:?}");
        cases.push(c);
    }
    // Start after block allocation. Compare each whole prefix to the same
    // bytes fed one at a time, re-entering through the public entry after
    // each input wait. Check the saved decompression state independently
    // of stack scratch, plus cursor, carry and the partially assembled CRC.
    for (bytes, states, crc) in [
        (
            b"\x17rE8P\x90\x83A\0\xff" as &[u8],
            &[42u32, 43, 44, 45, 46, 47, 48, 49, 50, 1] as &[u32],
            3180,
        ),
        (
            b"1AY&SY\x91\x02\xff\x7e\0\0\0\0\0",
            &[
                15u32, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28,
            ] as &[u32],
            3176,
        ),
    ] {
        assert_eq!(states.len(), bytes.len());
        let mut start = input(14, bytes);
        start[d + 40..d + 44].copy_from_slice(&1u32.to_le_bytes());
        start[z + 12..z + 16].fill(255);
        let mut saved = start.clone();
        for (i, &next) in states.iter().enumerate() {
            let mut prefix = start.clone();
            let n = i as u32 + 1;
            prefix[z + 8..z + 12].copy_from_slice(&n.to_le_bytes());
            let whole = entry_case(&m, &r, &registers, prefix);
            saved[z + 8..z + 12].copy_from_slice(&1u32.to_le_bytes());
            let byte = entry_case(&m, &r, &registers, saved);
            assert_eq!((byte.pc, byte.ret), (whole.pc, whole.ret));
            assert_eq!(byte.ret, Some(if next == 1 { 4 } else { 0 }));
            assert_eq!(&byte.after[d + 8..d + 12], next.to_le_bytes());
            assert_eq!(&byte.after[z..z + 8], (data + u64::from(n)).to_le_bytes());
            assert_eq!(&byte.after[z + 8..z + 12], [0; 4]);
            assert_eq!(&byte.after[z + 12..z + 16], (n - 1).to_le_bytes());
            assert_eq!(&byte.after[z + 16..z + 20], 1u32.to_le_bytes());
            let word = bytes[6..10]
                .iter()
                .take((n as usize).saturating_sub(6))
                .fold(0u32, |x, b| (x << 8) | u32::from(*b));
            assert_eq!(&byte.after[d + crc..d + crc + 4], word.to_le_bytes());
            assert!(
                byte.after[d..z + 20] == whole.after[d..z + 20],
                "saved state at {next}, {n} bytes"
            );
            saved = byte.after.clone();
            cases.extend([whole, byte]);
        }
        for pos in 0..6 {
            let mut broken = start.clone();
            broken[z + 128 + pos] ^= 0x80;
            let error = entry_case(&m, &r, &registers, broken);
            assert_eq!(error.ret, Some(u64::from((-4i32) as u32)));
            assert_eq!(
                &error.after[z..z + 8],
                (data + pos as u64 + 1).to_le_bytes()
            );
            cases.push(error);
        }
    }
    // The PC of a RET may be selected by a mutated table. An unknown
    // target is a residual exit and must not claim an executed RET.
    let inside = r.runs().values().next().unwrap()[1];
    for pc in [t.entries[1].target, 0x1b33b, inside] {
        let mut mem = input(11, b"h");
        mem[table..table + 4].copy_from_slice(&(pc.wrapping_sub(t.bias) as u32).to_le_bytes());
        let c = entry_case(&m, &r, &registers, mem);
        if pc == t.entries[1].target {
            assert_eq!(c.ret, Some(0));
        } else {
            assert_eq!((c.pc, c.ret), (pc, None));
        }
        cases.push(c);
    }
    let mut checked = 0;
    for with_result in [false, true] {
        let mut output = if with_result {
            r.emit_result()
        } else {
            r.emit()
        }
        .unwrap();
        if with_result {
            let (tracked, lines) = r.emit_result_with_sites().unwrap();
            assert_eq!(tracked.code, output.code);
            let mut owners = std::collections::BTreeSet::new();
            for (i, text) in tracked.code.lines().enumerate() {
                if text.contains("if (!ensure_bits(") {
                    let calls = &lines[&(i + 1)];
                    assert!(calls.len() > 1);
                    assert!(owners.insert(calls[0]));
                }
                if text.contains(".returned = 1, .rax =") {
                    let sites = &lines[&(i + 1)];
                    assert_eq!(sites.len(), 1);
                    assert!(text.contains(&format!("UINT64_C({:#x})", sites[0])));
                }
            }
            assert!(!owners.is_empty());
        }
        assert!(output.code.contains("switch ("));
        assert_eq!(
            output
                .code
                .matches("static inline int refill_byte(")
                .count(),
            1
        );
        // Four header loops keep the stream captured at function entry.
        // The other 37 reload it inside the loop, including on retries.
        assert_eq!(output.code.matches("!refill_byte(").count(), 5);
        assert_eq!(
            output
                .code
                .matches("static inline int ensure_bits(")
                .count(),
            1
        );
        assert_eq!(output.code.matches("!ensure_bits(").count(), 37);
        let breaks = output
            .code
            .lines()
            .filter(|l| l.contains("!ensure_bits(") && l.ends_with(" break;"))
            .count();
        assert_eq!(breaks, if with_result { 21 } else { 25 });
        if with_result {
            assert!(output.code.matches("goto ").count() <= 151);
            // A switch break means input exhaustion. Other errors still
            // set their own value and explicitly transfer to the same save.
            assert!(
                output
                    .code
                    .contains("set_result_0:;\n    return_code = 0;\nwrite_state:;")
            );
            assert!(output.code.contains(
                "set_result_neg4:;\n    return_code = (uint32_t)-4;\n    goto write_state;"
            ));
        }
        for (required, count) in [
            ("1", 9),
            ("3", 1),
            ("5", 1),
            ("8", 22),
            ("15", 1),
            ("bit_width", 3),
        ] {
            let call = format!("!ensure_bits(m, state_base, &buffered_bits, {required})");
            assert_eq!(output.code.matches(&call).count(), count, "missing {call}");
        }
        assert!(output.code.contains(
            "while (nirvana_signed32(*bit_count) < nirvana_signed32(required)) {\n        uint64_t input_stream = read64(state_base);\n        if (!refill_byte(m, state_base, input_stream, bit_count)) return 0;"
        ));
        for fragment in [
            "frame_base = stack_pointer - 296;",
            "read32(frame_base + 64)",
            "write32(frame_base + 16,",
            "uint32_t state = read32(bit_state + 8);",
            "uint32_t state_index = state - 11;",
            "buffered_bits -= 8;",
            "buffered_bits += 8u;",
            "write32(state_base + 32, ((uint64_t)bit_buffer << 8) | input_byte);",
            "switch ((uint64_t)target_pc)",
            "goto state_11;",
            "state_11:;",
            "goto write_state;",
        ] {
            assert!(output.code.contains(fragment), "missing {fragment}");
        }
        let residual = output.code.find("    default: {").unwrap();
        let join = output.code.find("\nwrite_state:;").unwrap();
        assert!(join > residual, "shared writeback inside a case");
        if with_result {
            for fragment in [
                "return_code = (uint32_t)-4;",
                "return_code = (uint32_t)-5;",
                "return_code = 4;",
                "set_result_0:;",
                "goto set_result_neg5;",
                ".returned = 1, .rax = return_code",
                ".pc = target_pc",
            ] {
                assert!(output.code.contains(fragment), "missing {fragment}");
            }
        } else {
            assert!(!output.code.contains("return_code"));
            assert!(output.code.contains("return target_pc;"));
        }
        assert_eq!(
            output
                .code
                .matches("input_stream = read64(state_base);")
                .count(),
            1
        );
        assert_eq!(
            output
                .code
                .matches("UINT32_C(1) << (bit_width & 31)")
                .count(),
            3
        );
        for expression in [
            "bit_offset = buffered_bits - bit_width;",
            "bit_offset = buffered_bits - 1;",
            "code_bits = (bit_buffer >> (bit_offset & 31)) &",
            "code_bits = ((uint64_t)code_bits << 1) |",
        ] {
            assert_eq!(output.code.matches(expression).count(), 3, "{expression}");
        }
        assert_eq!(
            output
                .code
                .matches("!refill_byte(m, state_base, input_stream, &buffered_bits)")
                .count(),
            4
        );
        assert_eq!(
            output
                .code
                .matches("while (nirvana_signed32(buffered_bits) <= 7)")
                .count(),
            4
        );
        for role in [
            "bit_state",
            "bit_buffer",
            "input_stream",
            "input_remaining",
            "input_cursor",
            "input_byte",
            "consumed_low",
            "consumed_high",
        ] {
            assert!(output.code.contains(role), "missing {role}");
        }
        for (index, e) in t.entries.iter().enumerate() {
            let key = format!("case {:#x}ULL:", e.target);
            let note = format!("/* initial state {}, slot {index} */", index + 11);
            assert!(
                output
                    .code
                    .lines()
                    .any(|l| l.contains(&key) && l.ends_with(&note)),
                "missing {key} {note}"
            );
        }
        if let Some(dir) = std::env::var_os("NIRVANA_BZIP2_ENTRY_REPLAY") {
            replay(
                &mut output,
                &dir,
                if with_result { "result.c" } else { "entry.c" },
            );
        }
        checked += compare_root_c(&output, &cases, m.image.memory_base, with_result);
    }
    assert_eq!(checked, 832);
}
