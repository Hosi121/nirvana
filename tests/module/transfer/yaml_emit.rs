//! Compare the input queue and scalar flags before the emitter dispatches
//! to its state handler. Exercise both physical and changed jump targets.
use super::yaml::{yaml_module, yaml_oracle};
use super::*;

fn scalar_cases() -> Vec<Vec<u8>> {
    let mut out = vec![
        "",
        "word",
        "a b",
        " leading",
        "trailing ",
        "---",
        "...",
        "--tail",
        "..end",
        "a, b",
        ": ",
        ":-",
        "? ",
        "?key",
        "- ",
        "-\n",
        " -",
        "a:b",
        "a: b",
        "a #b",
        "a#b",
        "\tabc",
        "a\tb",
        "\r\n",
        "\nb",
        "a\n",
        "a\nb",
        "a\n b",
        "a \nb",
        "a\n\nb",
        "a\u{85}b",
        "\u{85}",
        "\u{a0}",
        "a\u{2028}b",
        "a\u{2029}b",
        "a\u{feff}b",
        "ä",
        "日本語",
        "😀",
        "#😀",
        "😀 ",
        "?\u{85}",
        ":\u{2028}",
        "-\u{2029}",
        "a\u{7f}b",
        "a\0b",
    ]
    .into_iter()
    .map(|s| s.as_bytes().to_vec())
    .collect::<Vec<_>>();
    for c in b"#,[]{}&*!|>'\"%@\x60:?-" {
        out.push(vec![*c]);
        out.push(vec![b'a', *c, b'b']);
    }
    out.push("a: 文字\n".repeat(40).into_bytes());
    out
}

#[test]
#[ignore = "requires pinned LibYAML ELF and archive; see docs/evaluation.md"]
fn emitter_buffers_start_events_and_classifies_utf8_before_state_dispatch() {
    const RET: u64 = 0x19f96;
    const JMP: u64 = 0x1a136;
    const TABLE: u64 = 0x2bb60;
    const IMAGE: usize = 2048;
    let dir = native::Scratch::new();
    let m = yaml_module("yaml_emitter_emit");
    eprintln!("emitter table diagnostics: {:?}", m.jump_table_diagnostics);
    let projection = nirvana::codegen::module_region::recover(&m).unwrap();
    assert_eq!(projection.boundaries()[&RET], "RET");
    assert!(!projection.guards().contains_key(&JMP));
    let original = yaml_oracle(&dir.0, "yaml-emit.c");
    let reader = region(&m, &dir.0);
    let resume = resumable(&m, &dir.0, false);
    let mut coverage = Coverage::default();
    let mut flags = BTreeSet::new();
    let mut targets = BTreeSet::new();
    let mut ran = 0;
    let mut inputs = vec![(3, vec![]), (7, vec![]), (9, vec![])];
    inputs.extend(scalar_cases().into_iter().map(|s| (6, s)));
    for (i, (kind, text)) in inputs.iter().enumerate() {
        for unicode in [0, 1] {
            let mut regs = m.initial_registers();
            regs[7] = regs[4] - 32768;
            regs[6] = regs[7] + 512;
            for saved in [3, 5, 12, 13, 14, 15] {
                regs[saved] = (0x1337_1234_9876_0000 + saved as u64) ^ i as u64;
            }
            let state = (i % 18) as u64;
            let case = format!("i={i} kind={kind} state={state} unicode={unicode}");
            let reference = run(
                &original,
                &wire(&[regs[7], state, unicode, *kind, text.len() as u64], text),
            );
            assert_eq!(reference.len(), IMAGE * 2);
            let (before, after) = reference.split_at(IMAGE);
            let mut ram = m.image.memory.clone();
            let base = m.image.memory_offset(regs[7], IMAGE).unwrap();
            ram[base..base + IMAGE].copy_from_slice(before);
            let (stop, result) = if *kind == 6 {
                flags.insert(after[376..396].to_vec());
                let slot = m.image.memory_offset(TABLE + state * 4, 4).unwrap();
                if i % 9 == 0 && unicode == 1 {
                    // The original ELF remains the lifting input. Deliberately
                    // point one guest slot to a location outside its lifted code.
                    ram[slot..slot + 4].copy_from_slice(&(-0x1234_i32).to_le_bytes());
                }
                let delta = i32::from_le_bytes(ram[slot..slot + 4].try_into().unwrap());
                let pc = TABLE.checked_add_signed(i64::from(delta)).unwrap();
                targets.insert(pc);
                (JMP, (pc, None))
            } else {
                (RET, (RET, Some(1)))
            };
            let input = wire(&regs, &ram);
            let run_to = |instructions| {
                m.program
                    .run(
                        &regs,
                        m.image.memory_base,
                        &ram,
                        Limits {
                            instructions,
                            imports: 0,
                        },
                        &mut RejectImports,
                    )
                    .unwrap()
            };
            let probe = run_to(100_000);
            let index = probe
                .state
                .trace
                .iter()
                .position(|&pc| pc == stop)
                .unwrap_or_else(|| panic!("{case}: no {stop:#x}, status {:?}", probe.status));
            if stop == RET {
                assert_eq!(probe.status, Status::Returned(1), "{case}");
            }
            let report = run_to(index + usize::from(stop == JMP));
            assert_eq!(report.pc, result.0, "{case}");
            if let Some(answer) = result.1 {
                assert_eq!(report.state.registers[0], answer, "{case}");
            }
            // The current projection computes each destination but has
            // no lifted code there. Target validation precedes the next
            // instruction budget check, even for the original 18 slots.
            let expected = if stop == JMP {
                Status::UnknownTarget(result.0)
            } else {
                Status::Suspended(module_ir::Limit::Instructions)
            };
            assert_eq!(report.status, expected, "{case}");
            check_resumed(&report, &resume, &[], &input, &case);
            coverage.record(&report);
            ram[base..base + IMAGE].copy_from_slice(after);
            let stack = m.image.memory_offset(regs[4] - 88, 88).unwrap();
            for (j, r) in [3, 5, 12, 13, 14, 15].into_iter().enumerate() {
                let at = stack + 40 + j * 8;
                ram[at..at + 8].copy_from_slice(&regs[r].to_le_bytes());
            }
            let memory = &report.state.memory;
            if let Some(at) = (0..stack)
                .chain(stack + 40..memory.len())
                .find(|&at| ram[at] != memory[at])
            {
                panic!(
                    "{case}: unexpected RAM byte {at:#x}: expected {}, observed {}",
                    ram[at], memory[at]
                );
            }
            check_region(&reader, &input, &case, result.0, result.1, memory);
            ran += 1;
        }
    }
    assert_eq!(ran, 176);
    assert_eq!(flags.len(), 9);
    assert_eq!(targets.len(), 19);
    coverage.check(&m, 669, 70);
    assert!(targets.contains(&(TABLE - 0x1234)));
    eprintln!(
        "yaml_emitter_emit: {ran} cases, {} flag patterns, {} targets",
        flags.len(),
        targets.len()
    );
}
