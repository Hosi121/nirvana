use super::*;
use crate::support::ir::unary_value;
use nirvana::ir::UnaryOp as U;

fn word(width: Width, value: Expr) -> Expr {
    if width == Width::U64 {
        value
    } else {
        Expr::unary(U::Extract { start: 0, width }, value)
    }
}

fn kernel(width: Width, input: Expr, product_clip: bool, shift: u64, mask_delta: u64) -> Expr {
    let pair = word(
        width,
        b(
            B::Sub,
            input.clone(),
            b(
                B::And,
                b(B::Shr, input, c(1)),
                c(width.mask() / 3 + mask_delta),
            ),
        ),
    );
    let quad = word(
        width,
        b(
            B::Add,
            b(B::And, pair.clone(), c(width.mask() / 5)),
            b(B::And, b(B::Shr, pair, c(2)), c(width.mask() / 5)),
        ),
    );
    let byte = word(
        width,
        b(
            B::And,
            b(B::Add, quad.clone(), b(B::Shr, quad, c(4))),
            c(width.mask() / 17),
        ),
    );
    let product = b(B::Mul, byte, c(width.mask() / 255));
    let product = if product_clip {
        word(width, product)
    } else {
        product
    };
    b(B::Shr, product, c(shift))
}

#[test]
fn complete_word_sums_lower_to_a_count_and_wrong_masks_or_product_widths_decline() {
    for width in [Width::U32, Width::U64] {
        for mask_delta in [0, 1] {
            for count_delta in [0, 1] {
                let source = make(
                    vec![],
                    Control::Return(kernel(
                        width,
                        r(0),
                        true,
                        u64::from(width.bits() - 8) + count_delta,
                        mask_delta,
                    )),
                );
                let plan = SemanticPlan::analyze(&source);
                let recovered = plan.as_ref().map_or(0, |p| p.evidence().population_counts);
                assert_eq!(recovered, usize::from(mask_delta == 0 && count_delta == 0));
                if recovered != 0 {
                    let plan = plan.unwrap();
                    assert_eq!(plan.evidence().inputs, 1);
                    let lowering = plan.lowering(&source).unwrap();
                    assert!(lowering.validate());
                    for bits in 0..=64 {
                        let input = if bits == 64 {
                            u64::MAX
                        } else {
                            (1u64 << bits) - 1
                        };
                        let mut regs = vec![0; source.register_count()];
                        regs[0] = input;
                        let original = source.execute(&regs, 1).unwrap().value;
                        assert_eq!(
                            original,
                            unary_value(U::PopulationCount, input & width.mask())
                        );
                        regs.resize(lowering.program().register_count(), u64::MAX);
                        assert_eq!(
                            lowering.program().execute(&regs, 1).unwrap().value,
                            original
                        );
                    }
                }
            }
        }
    }
    // The final multiply must wrap at32 bits before >>24. An outer32-bit
    // result projection still retains spurious product bits in positions8..31.
    let wrong = make(
        vec![],
        Control::Return(word(Width::U32, kernel(Width::U32, r(0), false, 24, 0))),
    );
    assert_eq!(
        SemanticPlan::analyze(&wrong).map_or(0, |p| p.evidence().population_counts),
        0
    );
}

fn historical(width: Width) -> Program {
    let project = |value| word(width, value);
    split(&make(
        vec![
            set(0, Expr::load(r(x86::RDI), Width::U64)),
            set(8, project(r(0))),
            set(0, c(0x1234_ffff_9876_ffff)),
            set(9, b(B::Shr, r(8), c(1))),
            set(
                8,
                project(b(B::Sub, r(8), b(B::And, r(9), c(width.mask() / 3)))),
            ),
            store(8, r(0)),
            set(
                9,
                project(b(
                    B::Add,
                    b(B::And, r(8), c(width.mask() / 5)),
                    b(B::And, b(B::Shr, r(8), c(2)), c(width.mask() / 5)),
                )),
            ),
            set(
                10,
                project(b(
                    B::And,
                    b(B::Add, r(9), b(B::Shr, r(9), c(4))),
                    c(width.mask() / 17),
                )),
            ),
            set(11, project(b(B::Mul, r(10), c(width.mask() / 255)))),
            set(12, b(B::Shr, r(11), c(u64::from(width.bits() - 8)))),
            store(16, r(12)),
            set(0, Expr::load(address(24), Width::U64)),
        ],
        Control::Return(b(B::Xor, r(0), r(12))),
    ))
}

#[test]
fn reusing_a_register_between_kernel_reads_does_not_merge_distinct_inputs() {
    for width in [Width::U32, Width::U64] {
        let source = historical(width);
        let mut instructions = source.instructions().to_vec();
        // The shift used the earlier R8; subtraction now sees an unrelated R1.
        instructions[4].assignments.insert(0, set(8, r(1)));
        let source = Program::new(0, source.register_count(), instructions).unwrap();
        assert_eq!(
            SemanticPlan::analyze(&source).map_or(0, |p| p.evidence().population_counts),
            0
        );
    }
}

#[test]
fn captured_words_keep_historical_loads_all_public_registers_and_every_fault_cutoff() {
    for width in [Width::U32, Width::U64] {
        let source = historical(width);
        let plan = SemanticPlan::analyze(&source).unwrap();
        assert_eq!(plan.evidence().population_counts, 1);
        let lowering = plan.lowering(&source).unwrap();
        assert!(lowering.validate());
        let mut saw_fault = false;
        let mut saw_return = false;
        for bits in 0..=64 {
            let input = if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            for pointer in [4096, 4128, 4136, 4144, 4152, u64::MAX] {
                let mut ram = [0x5a; 64];
                if let Some(offset) = pointer.checked_sub(4096).filter(|&n| n <= 56) {
                    ram[offset as usize..offset as usize + 8].copy_from_slice(&input.to_le_bytes());
                }
                let mut regs = vec![0xabcdef01_87654321; source.register_count()];
                regs[x86::RDI] = pointer;
                for fresh in [0, u64::MAX] {
                    let mut extended = regs.clone();
                    extended.resize(lowering.program().register_count(), fresh);
                    for budget in 0..=source.instructions().len() + 1 {
                        let expected = source.run_with_memory(&regs, 4096, &ram, budget).unwrap();
                        let observed = lowering
                            .program()
                            .run_with_memory(&extended, 4096, &ram, budget)
                            .unwrap();
                        assert_eq!(
                            lowering.project_report(observed).unwrap(),
                            expected,
                            "{width:?} bits={bits} pointer={pointer} budget={budget} fresh={fresh}"
                        );
                        saw_fault |= matches!(expected.status, nirvana::ir::RunStatus::Fault(_));
                        saw_return |=
                            matches!(expected.status, nirvana::ir::RunStatus::Returned(_));
                    }
                }
            }
        }
        assert!(saw_fault && saw_return);
        // Changing the captured source or removing its declared word projection
        // cannot be justified by a correct population-count implementation.
        let mut instructions = lowering.program().instructions().to_vec();
        let count = instructions
            .iter_mut()
            .flat_map(|i| &mut i.assignments)
            .find(|a| matches!(a.value, Expr::Unary(U::PopulationCount, _)))
            .unwrap();
        count.value = Expr::unary(U::PopulationCount, r(0));
        let mutant = Program::new(0, lowering.program().register_count(), instructions).unwrap();
        assert!(!validate(&source, &plan, &mutant));
    }
}

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn word_sums_have_universal_ir_proofs_and_replayed_width_and_mask_mutants() {
    use nirvana::verify::{Solver, Verdict, pure_query};
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()))
        .with_timeout(std::time::Duration::from_secs(10));
    for width in [Width::U32, Width::U64] {
        let expected = Expr::unary(U::PopulationCount, word(width, r(0)));
        let correct = kernel(width, r(0), true, u64::from(width.bits() - 8), 0);
        assert_eq!(
            solver.check_query(&pure_query(&correct, &expected).unwrap()),
            Verdict::EquivalentUnderModel
        );
        let wrong = kernel(width, r(0), true, u64::from(width.bits() - 8), 1);
        assert!(matches!(
            solver.check_query(&pure_query(&wrong, &expected).unwrap()),
            Verdict::Counterexample(_)
        ));
    }
    let wrong_width = kernel(Width::U32, r(0), false, 24, 0);
    let expected = Expr::unary(U::PopulationCount, word(Width::U32, r(0)));
    assert!(matches!(
        solver.check_query(&pure_query(&wrong_width, &expected).unwrap()),
        Verdict::Counterexample(_)
    ));
}
