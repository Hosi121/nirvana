//! Actual object -> prepared display -> checked storage -> automatic lane groups.
use super::*;
use nirvana::lane_patterns::{PatternExpr, discover};

fn parameterized(expression: &PatternExpr) -> bool {
    match expression {
        PatternExpr::Lane => true,
        PatternExpr::Unary(_, value) => parameterized(value),
        PatternExpr::Binary(_, a, b) => parameterized(a) || parameterized(b),
        PatternExpr::Select(c, a, b) => parameterized(c) || parameterized(a) || parameterized(b),
        _ => false,
    }
}

fn checked_storage(bytes: &[u8]) -> (usize, Program, Vec<Reg>) {
    let (source, parameters) = prepared_storage(bytes);
    let prepared =
        nirvana::transform::loop_recovery::PreparedStorage::new(&source, &parameters).unwrap();
    (
        source.register_count(),
        prepared.compact().program().clone(),
        prepared.compact().registers().to_vec(),
    )
}

#[test]
#[ignore = "requires NIRVANA_REGION_OBJECT from the pinned Clang18 development fixture"]
fn actual_compiler_lane_discovery_has_varying_addresses_and_invariant_xor() {
    let directory = std::path::PathBuf::from(std::env::var("NIRVANA_REGION_OUTPUT").unwrap());
    std::fs::create_dir_all(&directory).unwrap();
    let bytes = std::fs::read(std::env::var("NIRVANA_REGION_OBJECT").unwrap()).unwrap();
    let (source_count, program, _registers) = checked_storage(&bytes);
    let program = &program;
    let found = discover(program).unwrap();
    assert!(found.belongs_to(program));
    assert_eq!(found.kernels().len(), 4);
    assert_eq!(found.groups().len(), 1, "{:#?}", found.kernels());
    let group = &found.groups()[0];
    assert_eq!(group.offsets, [1, 2, 3]);
    assert!(parameterized(&group.load_address));
    assert!(!parameterized(&group.update_expression));
    assert!(!parameterized(&group.store_address));
    let region = iteration(program);
    let interface = nirvana::block_verify::region::extraction::live_out::derive(&region).unwrap();
    assert!(interface.matches(&region));
    std::fs::write(
        directory.join("lanes.ir.txt"),
        format!(
            "entry={} registers={}\n{:#?}\n",
            program.cfg().block(program.cfg().entry()).start,
            program.register_count(),
            program.instructions()
        ),
    )
    .unwrap();
    std::fs::write(
        directory.join("lane-patterns.txt"),
        format!("{:#?}\n", found.groups()),
    )
    .unwrap();
    std::fs::write(
        directory.join("lane-interfaces.txt"),
        format!("{:#?}\n", interface.returns()),
    )
    .unwrap();
    println!(
        "LANE-DISCOVERY source_registers={} physical_registers={} kernels={} groups={} lanes={} offsets={:?} invariant_update=true varying_address=true source_bound=true interfaces={}",
        source_count,
        program.register_count(),
        found.kernels().len(),
        found.groups().len(),
        group.kernels.len(),
        group.offsets,
        interface.returns().len()
    );
}

#[allow(dead_code)]
#[path = "../../support/checked_c.rs"]
mod checked_c;
#[allow(dead_code)]
#[path = "../../support/native.rs"]
mod native;

#[test]
#[ignore = "requires NIRVANA_REGION_OBJECT, NIRVANA_REGION_OUTPUT and NIRVANA_Z3"]
fn actual_compiler_loop_proposal_records_gate_and_concrete_memory_behavior() {
    use nirvana::transform::rolled_loop::{self, EquivalenceProof, Outcome as RollOutcome};
    let directory = std::path::PathBuf::from(std::env::var("NIRVANA_REGION_OUTPUT").unwrap());
    std::fs::create_dir_all(&directory).unwrap();
    let bytes = std::fs::read(std::env::var("NIRVANA_REGION_OBJECT").unwrap()).unwrap();
    let machine = nirvana::frontend::lift_elf_auto(&bytes, "fixture")
        .unwrap()
        .program;
    let (_, source, registers) = checked_storage(&bytes);
    let found = discover(&source).unwrap();
    let proposal = rolled_loop::propose(&source, &found, 0).unwrap();
    std::fs::write(
        directory.join("automatic-source.ir.txt"),
        format!(
            "entry={} registers={}\n{:#?}\n",
            source.cfg().block(source.cfg().entry()).start,
            source.register_count(),
            source.instructions()
        ),
    )
    .unwrap();

    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap())
        .with_timeout(std::time::Duration::from_secs(15));
    let problem = proposal.verification_problem().unwrap();
    std::fs::write(
        directory.join("automatic.ir.txt"),
        format!("{:#?}\n", proposal.program().instructions()),
    )
    .unwrap();
    std::fs::write(
        directory.join("automatic-compare.smt2"),
        problem.query().smt2(),
    )
    .unwrap();
    std::fs::write(
        directory.join("automatic-complete.smt2"),
        problem.completion_query().smt2(),
    )
    .unwrap();
    if let Some(cases) = problem.input_partitions().unwrap() {
        for (n, script) in cases.smt2().enumerate() {
            std::fs::write(directory.join(format!("automatic-part-{n}.smt2")), script).unwrap();
        }
    }
    let start = std::time::Instant::now();
    let accepted = match problem.check(&solver) {
        RollOutcome::Verified(value) => {
            let contextual = value.in_context().unwrap();
            contextual.validate().unwrap();
            println!(
                "AUTOMATIC-CONTEXT outside={} original_region={} candidate_region={} future_reads_checked={}",
                contextual.evidence().outside_instructions,
                contextual.evidence().original_region_instructions,
                contextual.evidence().candidate_region_instructions,
                contextual.evidence().excluded_continuation_reads_checked,
            );
            let (method, checked) = match value.equivalence_proof() {
                EquivalenceProof::ExhaustivePartitions { checked } => ("partitions", *checked),
                EquivalenceProof::CutComposition(seal) => ("composition", seal.checked()),
            };
            println!("AUTOMATIC-GATE equivalent method={method} obligations={checked}");
            Some(value)
        }
        RollOutcome::Unknown(reason) => {
            println!("AUTOMATIC-GATE unknown reason={reason:?}");
            None
        }
        other => panic!("candidate failed its semantic gate: {other:?}"),
    };
    println!(
        "AUTOMATIC-ROLL verified={} envelope={:?} selectors={:?} instructions={} proof_ms={}",
        accepted.is_some(),
        proposal.envelope(),
        proposal.selectors(),
        proposal.program().instructions().len(),
        start.elapsed().as_millis()
    );
    if std::env::var_os("NIRVANA_REQUIRE_ROLL_PROOF").is_some() {
        assert!(
            accepted.is_some(),
            "strict acceptance gate requires a completed universal proof"
        );
    }
    // This diagnostic also checks unproved proposals concretely. The status
    // above remains Unknown, and the normal emitter keeps its original source.
    let candidate = accepted
        .as_ref()
        .map_or(proposal.program(), |value| value.program());
    let stack = registers
        .iter()
        .position(|&reg| reg == Reg(4))
        .map(Reg)
        .unwrap();
    let mut emitted = nirvana::readable::emit_readable_c_with_options(
        candidate,
        nirvana::readable::ReadableOptions {
            stack_register: Some(stack),
            recover_objects: true,
            coalesce_locals: true,
            compact_memory: true,
        },
    )
    .unwrap();
    std::fs::write(directory.join("automatic.c"), &emitted.code).unwrap();
    for reg in &mut emitted.parameters {
        *reg = registers[reg.0];
        assert!(reg.0 < machine.register_count());
    }
    check_candidate_c(
        &directory,
        "automatic",
        &machine,
        candidate,
        &emitted,
        |input| {
            let mut values: Vec<_> = registers
                .iter()
                .map(|reg| input.get(reg.0).copied().unwrap_or(u64::MAX))
                .collect();
            values.push(0);
            values
        },
    );
}

fn check_candidate_c(
    directory: &std::path::Path,
    prefix: &str,
    machine: &Program,
    candidate: &Program,
    emitted: &nirvana::readable::ReadableC,
    candidate_input: impl Fn(&[u64]) -> Vec<u64>,
) {
    let harness = checked_c::source_with_stack(emitted, machine.register_count(), 4, 512, 4600);
    let path = directory.join(format!("{prefix}-harness.c"));
    std::fs::write(&path, harness).unwrap();
    let vectors = std::fs::read_to_string("tools/corpora/structure-nested-v1.inputs.txt").unwrap();
    let mut rows = Vec::new();
    let mut expected = Vec::new();
    for line in vectors.lines().filter(|line| !line.trim().is_empty()) {
        let words: Vec<u64> = line
            .split_whitespace()
            .map(|word| word.parse().unwrap())
            .collect();
        for address in [4224u64, 4576, 4095, 4608, u64::MAX] {
            let mut memory: Vec<u8> = (0..512usize).map(|i| (i * 29 + 7) as u8).collect();
            for (n, value) in words.iter().enumerate() {
                if let Some(location) = address
                    .checked_add(n as u64 * 8)
                    .and_then(|v| v.checked_sub(4096))
                    .filter(|&v| v <= 504)
                {
                    memory[location as usize..location as usize + 8]
                        .copy_from_slice(&value.to_le_bytes());
                }
            }
            let mut input = vec![0; machine.register_count()];
            input[4] = 4600;
            input[7] = address;
            let left = machine
                .run_with_memory(&input, 4096, &memory, 8192)
                .unwrap();
            let compact_input = candidate_input(&input);
            let right = candidate
                .run_with_memory(&compact_input, 4096, &memory, 8192)
                .unwrap();
            assert_eq!(left.status, right.status);
            assert_eq!(left.state.memory, right.state.memory);
            let mut values = match left.status {
                RunStatus::Returned(value) => vec![0, 0, 0, 0, value],
                RunStatus::Fault(f) => vec![
                    1,
                    f.address,
                    match f.access {
                        nirvana::ir::AccessKind::Read => 1,
                        nirvana::ir::AccessKind::Write => 2,
                    },
                    f.width.bytes() as u64,
                    0,
                ],
                RunStatus::Suspended => panic!("machine suspended"),
            };
            values.extend(
                left.state
                    .memory
                    .chunks_exact(8)
                    .map(|b| u64::from_le_bytes(b.try_into().unwrap())),
            );
            expected.push(values);
            rows.push(format!(
                "{address} {} {} {} {}",
                words[0], words[1], words[2], words[3]
            ));
        }
    }
    for optimization in ["-O0", "-O2"] {
        let binary = directory.join(format!("{prefix}{optimization}"));
        native::compile_c(
            &path,
            &binary,
            &[
                optimization,
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
            ],
        );
        assert_eq!(
            native::run_fields(&binary, &(rows.join("\n") + "\n"), 69),
            expected
        );
        println!(
            "{}-C opt={optimization} cases={} all_ram=true faults=true ubsan=true",
            prefix.to_ascii_uppercase(),
            rows.len()
        );
    }
}

#[test]
#[ignore = "requires NIRVANA_REGION_OBJECT, NIRVANA_REGION_OUTPUT and NIRVANA_Z3"]
fn actual_compiler_loop_composition_checks_source_derived_lane_relations() {
    use nirvana::block_verify::region::composition;
    use nirvana::transform::rolled_loop;
    let directory = std::path::PathBuf::from(std::env::var("NIRVANA_REGION_OUTPUT").unwrap());
    std::fs::create_dir_all(&directory).unwrap();
    let bytes = std::fs::read(std::env::var("NIRVANA_REGION_OBJECT").unwrap()).unwrap();
    let (_, source, _) = checked_storage(&bytes);
    let discovery = discover(&source).unwrap();
    let proposal = rolled_loop::propose(&source, &discovery, 0).unwrap();
    let problem = proposal.verification_problem().unwrap();
    let local = problem.composition_problem().unwrap();
    assert_eq!(local.cuts().len(), proposal.rounds() + 1);
    std::fs::write(
        directory.join("composition-cuts.txt"),
        format!("{:#?}\n", local.cuts()),
    )
    .unwrap();
    for (n, obligation) in local.obligations().iter().enumerate() {
        std::fs::write(
            directory.join(format!("composition-{n}.smt2")),
            obligation.query().smt2(),
        )
        .unwrap();
        println!(
            "COMPOSITION-OBLIGATION index={n} cut={} kind={:?} bytes={}",
            obligation.cut(),
            obligation.kind(),
            obligation.query().smt2().len()
        );
    }
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap())
        .with_timeout(std::time::Duration::from_secs(15));
    let start = std::time::Instant::now();
    match local.check(&solver, std::time::Duration::from_secs(15)) {
        composition::Outcome::Verified(seal) => {
            assert!(seal.matches(problem.query()));
            println!(
                "COMPOSITION-GATE equivalent obligations={} ms={}",
                seal.checked(),
                start.elapsed().as_millis()
            );
        }
        composition::Outcome::Unproved(failure) => {
            let status = match &failure.verdict {
                Verdict::Counterexample(witness) => format!(
                    "local_counterexample before={:?} after={:?} ram_equal={} registers={:?}",
                    witness.before.status,
                    witness.after.status,
                    witness.before.state.memory == witness.after.state.memory,
                    witness
                        .before
                        .state
                        .registers
                        .iter()
                        .zip(&witness.after.state.registers)
                        .enumerate()
                        .filter_map(|(n, (a, b))| (a != b).then_some((n, a, b)))
                        .collect::<Vec<_>>()
                ),
                other => format!("{other:?}"),
            };
            panic!(
                "local obligation {} cut={} kind={:?} status={status}",
                failure.checked, failure.cut, failure.kind
            );
        }
    }
    assert_eq!(
        problem.completion_query().check(&solver),
        Verdict::EquivalentUnderModel
    );
}

#[test]
#[ignore = "requires NIRVANA_REGION_OBJECT, NIRVANA_REGION_OUTPUT and NIRVANA_Z3"]
fn actual_compiler_loop_recovery_chain_keeps_original_parameter_ids() {
    let directory = std::path::PathBuf::from(std::env::var("NIRVANA_REGION_OUTPUT").unwrap());
    std::fs::create_dir_all(&directory).unwrap();
    let bytes = std::fs::read(std::env::var("NIRVANA_REGION_OBJECT").unwrap()).unwrap();
    let machine = nirvana::frontend::lift_elf_auto(&bytes, "fixture")
        .unwrap()
        .program;
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap())
        .with_timeout(std::time::Duration::from_secs(15));
    let middle = nirvana::middle_ir::Function::from_low(&machine).unwrap();
    let emission = nirvana::readable::loop_recovery::emit_middle_c(
        &middle,
        nirvana::readable::ReadableOptions {
            stack_register: Some(Reg(4)),
            recover_objects: true,
            coalesce_locals: true,
            compact_memory: true,
        },
        &solver,
    )
    .unwrap();
    assert!(emission.accepted(), "{:?}", emission.retention());
    let recovered = emission
        .candidate()
        .unwrap()
        .recovery()
        .lane_recovery()
        .unwrap();
    let lowering = emission
        .baseline()
        .load_consumer_lowering
        .as_ref()
        .expect("strict seed load context");
    lowering.validate().unwrap();
    assert_eq!(
        recovered.source().instructions(),
        lowering.source().instructions()
    );
    assert_eq!(
        emission.entry_attempt().unwrap().status,
        nirvana::transform::loop_recovery::EntryStatus::UsedInIr
    );
    assert_eq!(recovered.entry_attempt().before_lanes, 3);
    assert_eq!(recovered.entry_attempt().after_lanes, 4);
    assert_eq!(
        recovered
            .contextual()
            .verified_region()
            .proposal()
            .lane_group()
            .offsets,
        [0, 1, 2, 3]
    );
    let source = recovered.source();
    let parameters = emission.baseline().parameters.clone();
    recovered.validate().unwrap();
    assert_eq!(recovered.parameters(), parameters);
    let output = emission.selected();
    assert_eq!(output.parameters, parameters);
    assert!(output.code.contains("input machine register 4"));
    assert!(output.code.contains("input machine register 7"));
    std::fs::write(directory.join("recovered.c"), &output.code).unwrap();
    println!(
        "RECOVERED-CHAIN source_registers={} compact_registers={} restored_registers={} parameters={:?} structured={}",
        source.register_count(),
        recovered.prepared().compact().program().register_count(),
        recovered.program().register_count(),
        output.parameters,
        output.fallback_reason.is_none()
    );
    check_candidate_c(
        &directory,
        "recovered",
        &machine,
        recovered.program(),
        output,
        |input| {
            let mut values = vec![u64::MAX; source.register_count()];
            values[..input.len()].copy_from_slice(input);
            recovered.extend_input(&values, u64::MAX).unwrap()
        },
    );
}

#[test]
#[ignore = "requires the pinned Clang18 NIRVANA_REGION_OBJECT and NIRVANA_Z3"]
fn actual_compiler_loop_entry_induction_proves_the_peeled_index_bound() {
    use nirvana::block_verify::region::invariants::{self, Phase};
    use nirvana::ir::{Assignment, BinaryOp, Expr};
    let directory = std::path::PathBuf::from(std::env::var("NIRVANA_REGION_OUTPUT").unwrap());
    std::fs::create_dir_all(&directory).unwrap();
    let bytes = std::fs::read(std::env::var("NIRVANA_REGION_OBJECT").unwrap()).unwrap();
    let machine = nirvana::frontend::lift_elf_auto(&bytes, "fixture")
        .unwrap()
        .program;
    let (display, parameters) = prepared_storage(&bytes);
    let prepared =
        nirvana::transform::loop_recovery::PreparedStorage::new(&display, &parameters).unwrap();
    let source = prepared.compact().program().clone();
    // Fixed expected equations independently check the generic SSA proposal.
    let r = |n| Expr::Register(Reg(n));
    let c = Expr::Const;
    let b = Expr::binary;
    let low = Expr::select(b(BinaryOp::Ult, r(5), c(1)), c(1), r(5));
    let normalizers = vec![
        Assignment {
            destination: Reg(5).into(),
            value: Expr::select(b(BinaryOp::Ult, c(4), low.clone()), c(4), low),
        },
        Assignment {
            destination: Reg(7).into(),
            value: Expr::select(
                b(BinaryOp::Ult, r(7), r(5)),
                r(7),
                b(BinaryOp::Sub, r(5), c(1)),
            ),
        },
        Assignment {
            destination: Reg(7).into(),
            value: b(BinaryOp::And, r(7), c(3)),
        },
    ];
    let discovery = discover(&source).unwrap();
    let base = nirvana::transform::rolled_loop::propose(&source, &discovery, 0).unwrap();
    let problem = nirvana::transform::loop_entry_facts::propose(&base)
        .unwrap()
        .expect("source SSA proposes the trip bound");
    assert_eq!(problem.header(), 32);
    assert_eq!(problem.normalizers(), normalizers);
    problem.validate().unwrap();
    for (name, phase) in [
        ("entry-facts-base.smt2", Phase::Base),
        ("entry-facts-feedback.smt2", Phase::Feedback),
    ] {
        std::fs::write(directory.join(name), problem.query(phase).smt2()).unwrap();
    }
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap())
        .with_timeout(std::time::Duration::from_secs(5));
    let start = std::time::Instant::now();
    let outcome = problem.check(&solver, std::time::Duration::from_secs(10));
    let invariants::Outcome::Verified(certificate) = outcome else {
        panic!("entry induction: {outcome:?}")
    };
    let caps = certificate.bit_caps(&source, 32).unwrap();
    assert_eq!(caps[7], 2);
    println!(
        "ENTRY-FACTS source_registers={} header=32 index=7 bits=2 queries=2 all_words=true all_ram=true ms={}",
        source.register_count(),
        start.elapsed().as_millis()
    );
    let certificate: std::sync::Arc<_> = certificate.into();
    let discovery = discover(&source).unwrap();
    let aligned = discovery
        .with_advisory_entry_caps(32, &[(Reg(7), 2)])
        .unwrap();
    assert_eq!(aligned.groups()[0].offsets, [0, 1, 2, 3]);
    let advisory_only = nirvana::transform::rolled_loop::propose(&source, &aligned, 0).unwrap();
    assert_eq!(advisory_only.source_region().input_bit_caps()[7], 64);
    println!("ENTRY-FACTS-LANES before=3 after=4 offsets=0,1,2,3");
    let proposal = nirvana::transform::rolled_loop::propose_with_invariants(
        &source,
        &aligned,
        0,
        &certificate,
    )
    .unwrap();
    assert_eq!(proposal.source_region().input_bit_caps()[7], 2);
    assert!(
        proposal
            .source_region()
            .entry_invariants()
            .unwrap()
            .matches(&source, 32)
    );
    let problem = proposal.verification_problem().unwrap();
    std::fs::write(
        directory.join("complete-lanes-comparison.smt2"),
        problem.query().smt2(),
    )
    .unwrap();
    std::fs::write(
        directory.join("complete-lanes-completion.smt2"),
        problem.completion_query().smt2(),
    )
    .unwrap();
    let composition = problem.composition_problem().unwrap();
    std::fs::write(
        directory.join("complete-lanes-cuts.txt"),
        format!("{:#?}\n", composition.cuts()),
    )
    .unwrap();
    for (n, obligation) in composition.obligations().iter().enumerate() {
        std::fs::write(
            directory.join(format!("complete-lanes-{n}.smt2")),
            obligation.query().smt2(),
        )
        .unwrap();
    }
    let outcome = problem.check(&solver);
    let nirvana::transform::rolled_loop::Outcome::Verified(verified) = outcome else {
        panic!("sealed entry facts must survive loop verification: {outcome:?}")
    };
    let method = match verified.equivalence_proof() {
        nirvana::transform::rolled_loop::EquivalenceProof::CutComposition(c) => {
            assert_eq!(c.checked(), 15);
            "composition-15"
        }
        _ => panic!("four-lane candidate must retain its cut proof"),
    };
    let contextual = verified.in_context().unwrap();
    contextual.validate().unwrap();
    println!("ENTRY-FACTS-CONTEXT verified=true source_bound=true index_bits=2");
    let expanded = prepared
        .compact()
        .expand_candidate(contextual.program())
        .unwrap();
    expanded.validate().unwrap();
    let output = nirvana::readable::emit_readable_c_with_options(
        expanded.program(),
        nirvana::readable::ReadableOptions {
            stack_register: Some(Reg(4)),
            recover_objects: true,
            coalesce_locals: true,
            compact_memory: true,
        },
    )
    .unwrap();
    assert_eq!(output.parameters, parameters);
    std::fs::write(directory.join("complete-lanes.c"), &output.code).unwrap();
    println!(
        "COMPLETE-LANES-C proof={method} source_registers={} candidate_registers={} instructions={} structured={} locals={} bytes={}",
        source.register_count(),
        expanded.program().register_count(),
        expanded.program().instructions().len(),
        output.fallback_reason.is_none(),
        output.locals.len(),
        output.code.len()
    );
    check_candidate_c(
        &directory,
        "complete-lanes",
        &machine,
        expanded.program(),
        &output,
        |input| {
            let mut values = vec![u64::MAX; display.register_count()];
            values[..input.len()].copy_from_slice(input);
            let allocated = prepared.storage().extend_input(&values, u64::MAX).unwrap();
            expanded.extend_input(&allocated, u64::MAX).unwrap()
        },
    );
}

#[test]
#[ignore = "requires pinned Clang18 BFS NIRVANA_GUARDED_OBJECT and NIRVANA_Z3"]
fn actual_guarded_traversal_selection_keeps_the_original_abi_and_full_endpoints() {
    let object = std::fs::read(std::env::var("NIRVANA_GUARDED_OBJECT").unwrap()).unwrap();
    let source = nirvana::frontend::lift_elf_auto(&object, "fixture")
        .unwrap()
        .program;
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap())
        .with_timeout(std::time::Duration::from_secs(15));
    let emission = nirvana::readable::loop_recovery::emit_readable_c(
        &source,
        nirvana::readable::ReadableOptions {
            stack_register: Some(Reg(4)),
            recover_objects: true,
            coalesce_locals: true,
            compact_memory: true,
        },
        &solver,
    )
    .unwrap();
    assert!(emission.accepted(), "{:?}", emission.retention());
    let candidate = emission.candidate().unwrap();
    assert_eq!(candidate.recovery().kind(), "guarded_regions");
    let recovery = candidate.recovery().guarded_recovery().unwrap();
    recovery.validate().unwrap();
    assert_eq!(
        emission.selected().parameters,
        emission.baseline().parameters
    );
    assert!(emission.selected().code.len() < emission.baseline().code.len());
    assert!(emission.selected().code.contains("for ("));
    assert_eq!(
        recovery.verified().proof().checked(),
        2 * (recovery.verified().proposal().entries().len() + 1)
    );
    assert!(recovery.verified().frame().outside_instructions > 0);
    let data = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tools/corpora/graph-traversals-v1.inputs.txt"
    ));
    let memory = |words: [u64; 4], pointer: u64| {
        let mut memory: Vec<_> = (0..512).map(|n| (n * 29 + 7) as u8).collect();
        for (n, value) in words.iter().enumerate() {
            if let Some(at) = pointer
                .checked_add(n as u64 * 8)
                .and_then(|a| a.checked_sub(4096))
                .filter(|&a| a <= 504)
            {
                memory[at as usize..at as usize + 8].copy_from_slice(&value.to_le_bytes());
            }
        }
        memory
    };
    for row in data
        .lines()
        .filter(|line| !line.trim().is_empty() && !line.trim_start().starts_with('#'))
    {
        let words: Vec<u64> = row.split_whitespace().map(|v| v.parse().unwrap()).collect();
        let words: [u64; 4] = words.try_into().unwrap();
        for pointer in [4224, 4095, 4607] {
            let ram = memory(words, pointer);
            let mut input = vec![0; source.register_count()];
            input[4] = 4600;
            input[7] = pointer;
            let expected = source.run_with_memory(&input, 4096, &ram, 8192).unwrap();
            for fresh in [0, u64::MAX] {
                let mut display = vec![fresh; recovery.source().register_count()];
                display[..input.len()].copy_from_slice(&input);
                let mapped = recovery.extend_input(&display, fresh).unwrap();
                let actual = recovery
                    .program()
                    .run_with_memory(&mapped, 4096, &ram, 8192)
                    .unwrap();
                assert_eq!(actual.status, expected.status);
                assert_eq!(actual.state.memory, expected.state.memory);
            }
        }
    }
}
