use nirvana::{frontend, ir::Reg, readable, verify::Solver, x86};

#[test]
#[ignore = "requires pinned GCC O2 NIRVANA_LATCH_OBJECT and NIRVANA_Z3"]
fn actual_queue_latch_recovery_retains_abi_boundaries_aliases_and_complete_ram() {
    let bytes = std::fs::read(std::env::var("NIRVANA_LATCH_OBJECT").unwrap()).unwrap();
    let source = frontend::lift_elf_auto(&bytes, "fixture").unwrap().program;
    let options = readable::ReadableOptions {
        stack_register: Some(Reg(x86::RSP)),
        recover_objects: true,
        coalesce_locals: true,
        compact_memory: true,
    };
    let baseline = readable::emit_readable_c_with_storage_provenance(&source, options).unwrap();
    let display = readable::loop_recovery::source(&baseline).unwrap();
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap());
    let emission = readable::loop_recovery::emit_readable_c(&source, options, &solver).unwrap();
    assert!(emission.accepted(), "{:?}", emission.retention());
    let candidate = emission.candidate().unwrap();
    assert_eq!(candidate.recovery().kind(), "loop_latches");
    let recovered = candidate.recovery().latch_recovery().unwrap();
    recovered.validate().unwrap();
    assert_eq!(recovered.source().instructions(), display.instructions());
    assert_eq!(
        recovered.source().register_count(),
        display.register_count()
    );
    let output = emission.selected();
    assert_eq!(baseline.code, emission.baseline().code);
    assert_eq!(output.parameters, baseline.parameters);
    assert!(output.fallback_reason.is_none());
    assert_eq!(output.code.matches("goto ").count(), 0);
    assert!(baseline.code.matches("goto ").count() > 0);
    assert!(recovered.verified().frame().outside_instructions > 0);
    println!(
        "latches: {:?}; proof={} frame={:?}",
        recovered.matched(),
        recovered.verified().proof().checked(),
        recovered.verified().frame()
    );
    let data = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tools/corpora/record-algorithms-v1.inputs.txt"
    ));
    let mut compared = 0;
    for row in data.lines().filter(|line| !line.trim().is_empty()) {
        let words: Vec<u64> = row.split_whitespace().map(|w| w.parse().unwrap()).collect();
        assert_eq!(words.len(), 4);
        for pointer in [4096u64, 4224, 4480, 4095, 4607] {
            let mut memory: Vec<_> = (0..512).map(|i| (i * 29 + 7) as u8).collect();
            for (n, word) in words.iter().enumerate() {
                if let Some(at) = pointer
                    .checked_add(n as u64 * 8)
                    .and_then(|p| p.checked_sub(4096))
                    .filter(|&p| p <= 504)
                {
                    memory[at as usize..at as usize + 8].copy_from_slice(&word.to_le_bytes());
                }
            }
            let mut input = vec![0; source.register_count()];
            input[x86::RSP] = 4600;
            input[x86::RDI] = pointer;
            let before = source
                .run_with_memory(&input, 4096, &memory, 16384)
                .unwrap();
            for fresh in [0, u64::MAX] {
                let mut input_display = vec![fresh; recovered.source().register_count()];
                input_display[..input.len()].copy_from_slice(&input);
                let input_candidate = recovered.extend_input(&input_display, fresh).unwrap();
                let after = recovered
                    .program()
                    .run_with_memory(&input_candidate, 4096, &memory, 16384)
                    .unwrap();
                assert_eq!(
                    before.status, after.status,
                    "pointer={pointer:#x},words={words:?}"
                );
                assert_eq!(before.state.memory, after.state.memory);
                compared += 1;
            }
        }
    }
    assert_eq!(compared, 1390);
}
