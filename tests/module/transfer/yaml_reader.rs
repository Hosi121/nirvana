//! Exercise the entire in-memory decoding loop, including how much input
//! and output survive a reader error halfway through a string.
use super::yaml::{yaml_module, yaml_oracle};
use super::*;

#[derive(Debug)]
struct Sample {
    raw: Vec<u8>,
    encoding: u64,
    eof: bool,
    offset: u64,
    request: u64,
    prefix: u64,
    shift: u64,
    text: Option<String>,
}

impl Sample {
    fn new(raw: Vec<u8>, encoding: u64) -> Self {
        Self {
            raw,
            encoding,
            eof: true,
            offset: 13,
            request: 1,
            prefix: 0,
            shift: 0,
            text: None,
        }
    }
}

fn encoded(text: &str, encoding: u64) -> Vec<u8> {
    match encoding {
        1 => text.as_bytes().to_vec(),
        2 => text.encode_utf16().flat_map(u16::to_le_bytes).collect(),
        3 => text.encode_utf16().flat_map(u16::to_be_bytes).collect(),
        _ => unreachable!(),
    }
}

fn samples() -> Vec<Sample> {
    let mut out = Vec::new();
    for encoding in 1..=3 {
        // Conversion widths, the ends of YAML's printable ranges, and
        // one loop that changes width at every character.
        for text in [
            "\t",
            "\n",
            "\r",
            " ",
            "~",
            "\u{85}",
            "\u{a0}",
            "\u{7ff}",
            "\u{800}",
            "\u{d7ff}",
            "\u{e000}",
            "\u{fffd}",
            "\u{10000}",
            "\u{10ffff}",
            "aß語🌿x",
            "語\n\t😄\u{85}\r\n",
        ] {
            for autodetect in [false, true] {
                let mut bytes = if autodetect {
                    encoded("\u{feff}", encoding)
                } else {
                    Vec::new()
                };
                bytes.extend(encoded(text, encoding));
                for eof in [false, true] {
                    let mut s = Sample::new(bytes.clone(), if autodetect { 0 } else { encoding });
                    s.eof = eof;
                    s.text = Some(text.into());
                    out.push(s);
                }
            }
        }
        // Illegal YAML code points are still well-formed Unicode. The
        // decoder must retain the valid prefix and report the byte offset.
        for c in [
            '\0', '\u{8}', '\u{b}', '\u{c}', '\u{e}', '\u{1f}', '\u{7f}', '\u{84}', '\u{86}',
            '\u{9f}', '\u{fffe}', '\u{ffff}',
        ] {
            out.push(Sample::new(encoded(&format!("λ{c}y"), encoding), encoding));
        }
    }
    for bytes in [
        &[0x80][..],
        &[0xff],
        &[0xf8],
        &[0xc2],
        &[0xc2, 0x7f],
        &[0xc0, 0x80],
        &[0xe0, 0x80, 0xaf],
        &[0xed, 0xa0, 0x80],
        &[0xed, 0xbf, 0xbf],
        &[0xe1, 0x80, 0x20],
        &[0xf0, 0x80, 0x80, 0x80],
        &[0xf0, 0x9f, 0x99],
        &[0xf0, 0x90, 0x80, 0xff],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf7, 0xbf, 0xbf, 0xbf],
    ] {
        let mut raw = b"ok".to_vec();
        raw.extend(bytes);
        out.push(Sample::new(raw, 1));
    }
    for encoding in [2, 3] {
        for units in [
            &[0xdc00][..],
            &[0xdfff],
            &[0xd800],
            &[0xdbff],
            &[0xd800, 0x41],
            &[0xdbff, 0xd800],
        ] {
            let mut raw = encoded("語", encoding);
            for &word in units {
                raw.extend(if encoding == 2 {
                    u16::to_le_bytes(word)
                } else {
                    u16::to_be_bytes(word)
                });
            }
            out.push(Sample::new(raw, encoding));
        }
        out.push(Sample::new(vec![0x20], encoding));
    }
    for text in ["z", "🌿", "---\r\n"] {
        let mut s = Sample::new(encoded(text, 1), 0);
        s.text = Some(text.into());
        out.push(s);
    }
    for prefix in [0, 1, 2] {
        let mut s = Sample::new(encoded("あ", 1), 1);
        s.request = prefix + 1;
        s.prefix = prefix;
        s.shift = if prefix == 0 { 5 } else { 0 };
        s.text = Some("q".repeat(prefix as usize) + "あ");
        out.push(s);
    }
    let mut limit = Sample::new(b"x".to_vec(), 1);
    limit.offset = i64::MAX as u64 - 1;
    limit.eof = false;
    out.push(limit);
    out
}

#[test]
#[ignore = "requires pinned LibYAML ELF and archive; see docs/evaluation.md"]
fn decode_raw_yaml_across_utf_widths_boms_and_rejected_octets() {
    const IMAGE: usize = 2048;
    const OUTPUT: usize = 1280;
    const RET: u64 = 0x1f179;
    let dir = native::Scratch::new();
    let m = yaml_module("yaml_parser_update_buffer");
    let original = yaml_oracle(&dir.0, "yaml-reader.c");
    let resume = resumable(&m, &dir.0, false);
    let reader = region(&m, &dir.0);
    let mut coverage = Coverage::default();
    let mut problems = std::collections::BTreeMap::new();
    let mut counts = [0, 0];
    for (i, s) in samples().into_iter().enumerate() {
        let mut regs = m.initial_registers();
        regs[7] = regs[4] - 32768 + (i % 2) as u64 * 8;
        regs[6] = s.request;
        for r in [3, 5, 12] {
            regs[r] = 0xdec0_1234_abcd_0000 ^ i as u64 ^ (r as u64) << 8;
        }
        let request = wire(
            &[
                regs[7],
                s.encoding,
                u64::from(s.eof),
                s.offset,
                s.request,
                s.raw.len() as u64,
                s.prefix,
                s.shift,
            ],
            &s.raw,
        );
        let response = run(&original, &request);
        assert_eq!(response.len(), IMAGE * 2 + 5 * 8 + 64);
        let (before, rest) = response.split_at(IMAGE);
        let (after, header) = rest.split_at(IMAGE);
        let word = |i: usize| u64::from_le_bytes(header[i * 8..(i + 1) * 8].try_into().unwrap());
        let answer = word(0);
        let case = format!("{i}: {s:?}");
        assert_eq!(answer, u64::from(s.text.is_some()), "{case}");
        counts[answer as usize] += 1;
        let base = m.image.memory_offset(regs[7], IMAGE).unwrap();
        let mut ram = m.image.memory.clone();
        ram[base..base + IMAGE].copy_from_slice(before);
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
        assert_eq!(report.status, Status::Returned(answer), "{case}");
        assert_eq!(report.state.trace.last(), Some(&RET), "{case}");
        ram[base..base + IMAGE].copy_from_slice(after);
        if let Some(mut text) = s.text {
            if s.eof {
                text.push('\0');
            }
            assert_eq!(word(2), text.len() as u64, "{case}");
            assert_eq!(word(3), text.chars().count() as u64, "{case}");
            assert_eq!(word(4), s.offset + s.raw.len() as u64, "{case}");
            assert_eq!(
                &after[OUTPUT..OUTPUT + text.len()],
                text.as_bytes(),
                "{case}"
            );
        } else {
            // Resolve the native error text against the immutable guest
            // image. This also works for linker-merged suffix strings.
            let message = &header[5 * 8..];
            let n = message.iter().position(|&b| b == 0).unwrap();
            assert_ne!(n, 0);
            let message = &message[..=n];
            let addr = *problems.entry(message.to_vec()).or_insert_with(|| {
                let mut found = m
                    .image
                    .memory
                    .windows(message.len())
                    .enumerate()
                    .filter_map(|(i, bytes)| (bytes == message).then_some(i));
                let index = found.next().expect("diagnostic in pinned ELF");
                assert_eq!(found.next(), None, "ambiguous diagnostic");
                m.image.memory_base + index as u64
            });
            let at = base + word(1) as usize;
            ram[at..at + 8].copy_from_slice(&addr.to_le_bytes());
        }
        // The original leaf saves these registers, with no stack locals.
        let sp = m.image.memory_offset(regs[4] - 24, 24).unwrap();
        for (j, r) in [3, 5, 12].into_iter().enumerate() {
            ram[sp + 8 * j..sp + 8 * j + 8].copy_from_slice(&regs[r].to_le_bytes());
            assert_eq!(report.state.registers[r], regs[r], "{case}");
        }
        if let Some(index) = ram
            .iter()
            .zip(&report.state.memory)
            .position(|(a, b)| a != b)
        {
            panic!(
                "{case}: byte {index:#x}, expected {}, got {}",
                ram[index], report.state.memory[index]
            );
        }
        check_resumed(&report, &resume, &[], &input, &case);
        check_region(&reader, &input, &case, RET, Some(answer), &ram);
        coverage.record(&report);
    }
    coverage.check(&m, 403, 42);
    eprintln!(
        "yaml_parser_update_buffer: {counts:?} errors/successes, {} diagnostics",
        problems.len()
    );
    assert_eq!(counts, [66, 198]);
    assert_eq!(problems.len(), 11);
}
