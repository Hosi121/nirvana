use super::yaml::{yaml_module, yaml_oracle};
use super::*;

#[test]
#[ignore = "requires pinned LibYAML ELF and archive; see docs/evaluation.md"]
fn scanner_dequeues_real_tokens_and_stops_before_an_empty_queue_refill() {
    const IMAGE: usize = 2048;
    const RECORD: usize = 24 + 2 * IMAGE;
    const RET: u64 = 0x299b9;
    let dir = native::Scratch::new();
    let m = yaml_module("yaml_parser_scan");
    let original = yaml_oracle(&dir.0, "yaml-scan.c");
    let projection = nirvana::codegen::module_region::recover(&m).unwrap();
    assert_eq!(projection.boundaries().len(), 4);
    assert_eq!(projection.boundaries()[&RET], "RET");
    let reader = region(&m, &dir.0);
    let resume = resumable(&m, &dir.0, false);
    let mut visits = BTreeSet::new();
    let mut total = 0;
    let mut ran = 0;
    for shift in [0, 8] {
        let mut regs = m.initial_registers();
        regs[7] = ((regs[4] - 32768) & !15) | shift;
        regs[6] = regs[7] + 1200;
        let start = m.image.memory_offset(regs[7], IMAGE).unwrap();
        let records = run(&original, &regs[7].to_le_bytes());
        assert_eq!(records.len(), RECORD * 39);
        let mut kinds = BTreeSet::new();
        let mut stops = [0; 3];
        for (i, record) in records.chunks_exact(RECORD).enumerate() {
            let word = |j: usize| u64::from_le_bytes(record[8 * j..8 * j + 8].try_into().unwrap());
            let (kind, stop, answer) = (word(0), word(1), word(2));
            assert_eq!(kind == 0, stop != 0);
            stops[stop as usize] += 1;
            kinds.insert(kind);
            let case = format!("shift={shift} token={i} type={kind} stop={stop}");
            let (before, after) = record[24..].split_at(IMAGE);
            let mut ram = m.image.memory.clone();
            ram[start..start + IMAGE].copy_from_slice(before);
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
            ram[start..start + IMAGE].copy_from_slice(after);
            assert!(
                report.state.memory == ram,
                "scanner wrote unexpected bytes for {case}"
            );
            check_resumed(&report, &resume, &[], &input, &case);
            check_region(&reader, &input, &case, RET, Some(answer), &ram);
            visits.extend(report.state.trace.iter().copied());
            total += report.state.trace.len();
            ran += 1;
        }
        assert_eq!(kinds, (0..=21).collect());
        assert_eq!(stops, [37, 1, 1]);
    }

    // No host library call with a null argument. The assertion and refill
    // exits are checked against the bytes before their CALL instruction.
    for (pc, steps) in [(0x299fb, 8), (0x29a1a, 10), (0x299c9, 23)] {
        let mut regs = m.initial_registers();
        let parser = regs[4] - 32768;
        let token = parser + 1200;
        regs[7] = if pc == 0x299fb { 0 } else { parser };
        regs[6] = if pc == 0x29a1a { 0 } else { token };
        let offset = m.image.memory_offset(parser, IMAGE).unwrap();
        let mut ram = m.image.memory.clone();
        ram[offset..offset + IMAGE].fill(0);
        let dst = m.image.memory_offset(token, 80).unwrap();
        ram[dst..dst + 80].fill(0xa5);
        let input = wire(&regs, &ram);
        let report = m
            .program
            .run(
                &regs,
                m.image.memory_base,
                &ram,
                Limits {
                    instructions: steps,
                    imports: 0,
                },
                &mut RejectImports,
            )
            .unwrap();
        assert_eq!(projection.boundaries()[&pc], "CALL");
        assert_eq!(
            report.status,
            Status::Suspended(module_ir::Limit::Instructions)
        );
        assert_eq!(report.pc, pc);
        if pc == 0x299c9 {
            ram[dst..dst + 80].fill(0);
            let sp = m.image.memory_offset(regs[4] - 24, 16).unwrap();
            ram[sp..sp + 8].copy_from_slice(&parser.to_le_bytes());
            ram[sp + 8..sp + 16].copy_from_slice(&token.to_le_bytes());
        }
        assert!(
            report.state.memory == ram,
            "unexpected stores before {pc:#x}"
        );
        check_region(&reader, &input, &format!("call={pc:#x}"), pc, None, &ram);
        visits.extend(report.state.trace.iter().copied());
        total += report.state.trace.len();
    }
    let covered: BTreeSet<u64> = projection
        .program()
        .cfg()
        .instructions()
        .iter()
        .flat_map(|i| {
            projection
                .runs()
                .get(&i.address)
                .map_or(std::slice::from_ref(&i.address), Vec::as_slice)
        })
        .copied()
        .collect();
    let observed = visits
        .into_iter()
        .chain(projection.boundaries().keys().copied())
        .collect::<BTreeSet<_>>();
    assert_eq!(covered.len(), 56);
    assert_eq!(observed, covered);
    eprintln!(
        "yaml_parser_scan: {ran} native comparisons plus three CALL stops, {total} steps, {} distinct PCs with boundaries",
        observed.len()
    );
}
