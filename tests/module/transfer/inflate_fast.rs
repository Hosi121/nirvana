//! A leaf decoder with overlapping copies, second-level tables, a sliding
//! window, early stops, and three distinct error exits.
use super::zlib::{zlib_module, zlib_oracle};
use super::*;

const LENGTHS: [usize; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const DISTANCES: [usize; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];

#[derive(Default)]
struct Bits(Vec<u8>);

impl Bits {
    fn put(&mut self, number: usize, width: usize) {
        assert!(number < 1 << width);
        self.0.extend((0..width).map(|i| ((number >> i) & 1) as u8));
    }
    fn code(&mut self, number: usize, width: usize) {
        self.put(
            number.reverse_bits() >> (usize::BITS as usize - width),
            width,
        );
    }
    // Fixed DEFLATE literal/length codes, including the two reserved codes.
    fn symbol(&mut self, sym: usize) {
        match sym {
            0..=143 => self.code(0x30 + sym, 8),
            144..=255 => self.code(0x190 + sym - 144, 9),
            256..=279 => self.code(sym - 256, 7),
            280..=287 => self.code(0xc0 + sym - 280, 8),
            _ => unreachable!(),
        }
    }
    fn distance(&mut self, sym: usize, nested: bool) {
        // The alternative tree has one 1-bit code, one 5-bit code, and
        // thirty 6-bit codes. A 1-bit root forces a subtable for symbols 1..31.
        match (nested, sym) {
            (false, _) => self.code(sym, 5),
            (true, 0) => self.code(0, 1),
            (true, 1) => self.code(16, 5),
            (true, _) => self.code(32 + sym, 6),
        }
    }
    fn copy(&mut self, count: usize, distance: usize, nested: bool) {
        let i = LENGTHS.partition_point(|&v| v <= count) - 1;
        let j = DISTANCES.partition_point(|&v| v <= distance) - 1;
        self.symbol(257 + i);
        self.put(
            count - LENGTHS[i],
            if i == 28 {
                0
            } else {
                (i / 4).saturating_sub(1)
            },
        );
        self.distance(j, nested);
        self.put(distance - DISTANCES[j], (j / 2).saturating_sub(1));
    }
    fn bytes(&self, held: usize) -> (u64, Vec<u8>) {
        let pack = |bits: &[u8]| bits.iter().rev().fold(0, |acc, bit| 2 * acc + bit);
        let mut bytes: Vec<u8> = self.0[held..].chunks(8).map(pack).collect();
        bytes.extend([0xa5; 8]);
        (pack(&self.0[..held]).into(), bytes)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exit {
    Limited,
    End,
    Bad,
}

struct Sample {
    bits: Bits,
    prefix: usize,
    available: usize,
    history: usize,
    next: usize,
    exit: Exit,
    written: usize,
    minimum_input: bool,
    sanity_control: Option<bool>,
}

impl Sample {
    fn new(exit: Exit, written: usize) -> Self {
        Self {
            bits: Bits::default(),
            prefix: 0,
            available: 640,
            history: 0,
            next: 0,
            exit,
            written,
            minimum_input: false,
            sanity_control: None,
        }
    }
}

fn samples(nested: bool) -> Vec<Sample> {
    let mut cases = vec![Sample::new(Exit::End, 0)];
    let mut literals = Sample::new(Exit::End, 256);
    for byte in 0..=255 {
        literals.bits.symbol(byte);
    }
    cases.push(literals);
    for minimum_input in [false, true] {
        let mut s = Sample::new(Exit::Limited, 1);
        s.minimum_input = minimum_input;
        if !minimum_input {
            s.available = 258;
        }
        for x in 97..=99 {
            s.bits.symbol(x);
        }
        cases.push(s);
    }
    // Cross the root/subtable boundaries and both ends of the history.
    for (j, &start) in DISTANCES.iter().enumerate() {
        let end = DISTANCES.get(j + 1).copied().unwrap_or(32769) - 1;
        let len = LENGTHS[j % LENGTHS.len()];
        let last = LENGTHS.get(j + 1).copied().unwrap_or(259) - 1;
        for (distance, count, next) in [(start, len, 0), (end, last, end / 2)] {
            let mut s = Sample::new(Exit::End, count);
            s.history = 32768;
            s.next = next;
            s.bits.copy(count, distance, nested);
            cases.push(s);
        }
    }
    // A short prefix can satisfy some or all of the distance. Exercise
    // each remainder of the three-byte copy loop, including self overlap.
    for len in [3, 4, 5, 9, 11, 18, 67, 257, 258] {
        for (prefix, distance) in [(3, 1), (4, 4), (2, 7), (0, 21)] {
            let mut s = Sample::new(Exit::End, len);
            s.prefix = prefix;
            s.history = 64;
            s.next = 64;
            s.bits.copy(len, distance, nested);
            cases.push(s);
        }
    }
    for sym in [286, 287] {
        let mut s = Sample::new(Exit::Bad, 0);
        s.bits.symbol(sym);
        cases.push(s);
    }
    for sym in [30, 31] {
        let mut s = Sample::new(Exit::Bad, 0);
        s.bits.symbol(257);
        s.bits.distance(sym, nested);
        cases.push(s);
    }
    for distance in [4, 32768] {
        let mut s = Sample::new(Exit::Bad, 1);
        s.bits.symbol(42);
        s.bits.copy(3, distance, nested);
        cases.push(s);
    }
    // Read the last three window bytes, then two at index zero, then
    // switch to the output just produced. Cover both sides of the loop
    // that copies any remaining output in groups of three.
    for len in [7, 18] {
        let mut s = Sample::new(Exit::End, len);
        s.history = 32768;
        s.next = 2;
        s.bits.copy(len, 5, nested);
        cases.push(s);
    }
    // An internal-state control, not a claim about public zlib inputs.
    // Keep the compressed bytes and initialized history identical, vary
    // only the check of a distance one byte beyond the reported history.
    for strict in [true, false] {
        let mut s = if strict {
            Sample::new(Exit::Bad, 0)
        } else {
            Sample::new(Exit::End, 7)
        };
        s.history = 6;
        s.next = 6;
        s.sanity_control = Some(strict);
        s.bits.copy(7, 7, nested);
        cases.push(s);
    }
    for s in &mut cases {
        s.bits.symbol(256);
    }
    cases
}

fn long_codes() -> Vec<Sample> {
    // The two final codes of the complete trees are 0x7ffe and 0x7fff.
    // Vary the initial bit count over 0..7. Some lengths need a new byte,
    // and the 13-bit distance can need *two* bytes after its 15-bit code.
    (0..8)
        .map(|i| {
            let mut s = Sample::new(Exit::End, 227 + 4 * i);
            s.history = 32768;
            s.bits.code(0x7fff, 15); // length code 284
            s.bits.put(i * 4, 5);
            s.bits.code(0x7fff, 15); // distance code 29
            s.bits.put(8191 * i / 7, 13);
            s.bits.code(0x7ffe, 15); // end of block
            s
        })
        .collect()
}

#[test]
#[ignore = "requires pinned zlib ELF and archive; see docs/evaluation.md"]
fn fast_decoder_matches_native_stream_updates_window_copies_and_errors() {
    let dir = native::Scratch::new();
    let original = zlib_oracle(&dir.0, &["inffast.c", "inftrees.c"], "inflate-fast.c");
    let m = zlib_module("inflate_fast");
    for (address, message) in [
        (0x210d2, "invalid literal/length code\0"),
        (0x210ee, "invalid distance code\0"),
        (0x21104, "invalid distance too far back\0"),
    ] {
        let at = m.image.memory_offset(address, message.len()).unwrap();
        assert_eq!(&m.image.memory[at..at + message.len()], message.as_bytes());
    }
    let reader = region(&m, &dir.0);
    let resume = resumable(&m, &dir.0, false);
    let mut coverage = Coverage::default();
    let mut exits = [0; 3];
    for (kind, cases) in [(0, samples(false)), (1, samples(true)), (2, long_codes())] {
        for (i, s) in cases.into_iter().enumerate() {
            let held = if s.sanity_control.is_some() { 0 } else { i % 8 };
            let (hold, mut bytes) = s.bits.bytes(held);
            if s.minimum_input {
                bytes.truncate(6);
            }
            let mut regs = m.initial_registers();
            for save in [3, 5, 12, 13, 14, 15] {
                regs[save] = 0xa5a5_0000_0000_0000 + save as u64;
            }
            let start = s.prefix + s.available;
            let base = regs[4] - 49152;
            regs[7] = base;
            regs[6] = start as u64;
            let request = wire(
                &[
                    base,
                    bytes.len() as u64,
                    s.available as u64,
                    s.prefix as u64,
                    held as u64,
                    hold,
                    s.history as u64,
                    s.next as u64,
                    kind,
                    u64::from(s.sanity_control.unwrap_or(true)),
                ],
                &bytes,
            );
            let case = format!("table={kind} sample={i} held={held} bytes={bytes:x?}");
            let oracle = run(&original, &request);
            let frame = (oracle.len() - 24) / 2;
            assert!(frame < 49152 - 104);
            let (before, rest) = oracle.split_at(frame);
            let (after, words) = rest.split_at(frame);
            let word = |i: usize| u64::from_le_bytes(words[8 * i..8 * i + 8].try_into().unwrap());
            assert_eq!(word(0), s.exit as u64, "{case}");
            assert!(word(1) <= bytes.len() as u64, "{case}");
            if kind == 2 {
                assert_eq!(word(1), (63 - held).div_ceil(8) as u64, "{case}");
            }
            assert_eq!(word(2), s.written as u64, "{case}");
            exits[s.exit as usize] += 1;
            let mut ram = m.image.memory.clone();
            let offset = m.image.memory_offset(base, frame).unwrap();
            ram[offset..offset + frame].copy_from_slice(before);
            let input = wire(&regs, &ram);
            let report = m
                .program
                .run(
                    &regs,
                    m.image.memory_base,
                    &ram,
                    Limits {
                        instructions: STEPS,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            let Status::Returned(rax) = report.status else {
                panic!("{case}: {:?}", report.status);
            };
            assert_eq!(report.state.trace.last(), Some(&0x1acfc), "{case}");
            for save in [3, 5, 12, 13, 14, 15] {
                assert_eq!(report.state.registers[save], regs[save], "{case}");
            }
            ram[offset..offset + frame].copy_from_slice(after);
            // Six saves and 56 bytes below the stack pointer belong to
            // the pinned leaf. Its scratch bytes are checked by generated C.
            let scratch = m.image.memory_offset(regs[4] - 104, 104).unwrap();
            let memory = &report.state.memory;
            if let Some(at) = (0..scratch)
                .chain(scratch + 104..ram.len())
                .find(|&pos| ram[pos] != memory[pos])
            {
                panic!(
                    "{case}: unexpected RAM byte {at:#x}: expected {}, observed {}",
                    ram[at], memory[at]
                );
            }
            coverage.record(&report);
            // The C source returns void. Compare machine RAX only between
            // the lifted execution and the two generated views.
            check_resumed(&report, &resume, &[], &input, &case);
            check_region(&reader, &input, &case, 0x1acfc, Some(rax), memory);
        }
    }
    assert_eq!(exits, [4, 210, 14]);
    coverage.check(&m, m.program.instructions().len(), 37);
    eprintln!("inflate_fast: {exits:?} at LEN/TYPE/BAD");
}
