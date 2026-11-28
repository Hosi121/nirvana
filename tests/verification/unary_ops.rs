use crate::support::ir::{c, r, unary_value};
use nirvana::ir::{BinaryOp as B, Expr, UnaryOp as U, Width};
use nirvana::verify::{self, Solver, UnknownReason, Verdict};
const WIDTHS: [Width; 4] = [Width::U8, Width::U16, Width::U32, Width::U64];

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn zero_counts_preserve_word_boundaries_and_replay_wrong_widths() {
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()))
        .with_timeout(std::time::Duration::from_secs(10));
    for width in WIDTHS {
        let leading = Expr::unary(U::CountLeadingZeros(width), r(0));
        let leading64 = Expr::binary(
            B::Sub,
            Expr::unary(
                U::CountLeadingZeros(Width::U64),
                Expr::binary(B::And, r(0), c(width.mask())),
            ),
            c(u64::from(64 - width.bits())),
        );
        let trailing = Expr::unary(U::CountTrailingZeros(width), r(0));
        let trailing64 = Expr::unary(
            U::CountTrailingZeros(Width::U64),
            Expr::binary(B::Or, r(0), c(!width.mask())),
        );
        for (a, b) in [(leading, leading64), (trailing, trailing64)] {
            assert_eq!(
                solver.check_query(&verify::pure_query(&a, &b).unwrap()),
                Verdict::EquivalentUnderModel
            );
        }
    }
    for operation in [U::CountLeadingZeros, U::CountTrailingZeros] {
        let a = Expr::unary(operation(Width::U32), r(0));
        let b = Expr::unary(operation(Width::U64), r(0));
        let Verdict::Counterexample(witness) =
            solver.check_query(&verify::pure_query(&a, &b).unwrap())
        else {
            panic!("changing the word boundary must produce a replayed counterexample");
        };
        let value = witness
            .registers
            .iter()
            .find(|(reg, _)| reg.0 == 0)
            .unwrap()
            .1;
        assert_eq!(witness.before, unary_value(operation(Width::U32), value));
        assert_eq!(witness.after, unary_value(operation(Width::U64), value));
        assert_ne!(witness.before, witness.after);
    }
}

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn population_count_smt_preserves_both_halves_and_replays_a_truncated_mutant() {
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()))
        .with_timeout(std::time::Duration::from_secs(10));
    let count = |e| Expr::unary(U::PopulationCount, e);
    let full = count(r(0));
    let low = count(Expr::unary(
        U::Extract {
            start: 0,
            width: Width::U32,
        },
        r(0),
    ));
    let high = count(Expr::binary(B::Shr, r(0), c(32)));
    let halves = Expr::binary(B::Add, low.clone(), high);
    assert_eq!(
        solver.check_query(&verify::pure_query(&full, &halves).unwrap()),
        Verdict::EquivalentUnderModel
    );
    let Verdict::Counterexample(witness) =
        solver.check_query(&verify::pure_query(&full, &low).unwrap())
    else {
        panic!("discarding the upper word must have a concrete counterexample");
    };
    let value = witness
        .registers
        .iter()
        .find(|(reg, _)| reg.0 == 0)
        .unwrap()
        .1;
    assert_eq!(witness.before, unary_value(U::PopulationCount, value));
    assert_eq!(
        witness.after,
        unary_value(U::PopulationCount, value & u64::from(u32::MAX))
    );
    assert_ne!(witness.before, witness.after);
}

fn unary(width: Width, value: Expr) -> Expr {
    Expr::unary(U::SignExtend(width), value)
}
fn expanded(width: Width, value: Expr) -> Expr {
    let sign = c(1u64 << (width.bits() - 1));
    Expr::binary(
        B::Sub,
        Expr::binary(
            B::Xor,
            Expr::binary(B::And, value, c(width.mask())),
            sign.clone(),
        ),
        sign,
    )
}

#[test]
fn extension_proofs_keep_memory_and_nested_expression_limits_explicit() {
    let load = unary(Width::U8, Expr::load(c(0), Width::U64));
    assert_eq!(
        verify::pure_query(&load, &c(0)).unwrap_err(),
        UnknownReason::MemoryExpression
    );
    let mut deep = r(0);
    for _ in 0..258 {
        deep = unary(Width::U8, deep);
    }
    assert_eq!(
        verify::pure_query(&deep, &r(0)).unwrap_err(),
        UnknownReason::ResourceLimit
    );
    for width in WIDTHS {
        let q = verify::pure_query(&unary(width, r(0)), &expanded(width, r(0))).unwrap();
        assert_eq!(q.register_indices(), &[0]);
        if width != Width::U64 {
            assert!(
                q.smt2()
                    .contains(&format!("(_ sign_extend {})", 64 - width.bits()))
            );
        }
    }
}

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn all_word_extensions_and_nested_widths_have_universal_checks_and_replayed_mutants() {
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()));
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/verification/sign-extend");
    std::fs::create_dir_all(&root).unwrap();
    let mut equal = 0;
    let mut broken = 0;
    let save = |name: &str, a: &Expr, b: &Expr| {
        let query = verify::pure_query(a, b).unwrap();
        std::fs::write(
            root.join(format!("{name}.smt2")),
            format!("{}(check-sat)\n", query.smt2()),
        )
        .unwrap();
        let verdict = solver.check_query(&query);
        std::fs::write(root.join(format!("{name}.out")), format!("{verdict:?}\n")).unwrap();
        verdict
    };
    for width in WIDTHS {
        let a = unary(width, r(0));
        let b = expanded(width, r(0));
        assert_eq!(
            save(&format!("width-{}", width.bits()), &a, &b),
            Verdict::EquivalentUnderModel
        );
        equal += 1;
        for inner in WIDTHS {
            let nested = unary(width, unary(inner, r(0)));
            let simplified = nirvana::simplify::simplify(&nested);
            let expected = if width.min(inner) == Width::U64 {
                r(0)
            } else {
                unary(width.min(inner), r(0))
            };
            assert_eq!(simplified, expected);
            assert_eq!(
                save(
                    &format!("nested-{}-{}", width.bits(), inner.bits()),
                    &nested,
                    &simplified
                ),
                Verdict::EquivalentUnderModel
            );
            equal += 1;
        }
        if width == Width::U64 {
            continue;
        }
        let wrong = Expr::binary(B::And, r(0), c(width.mask()));
        let Verdict::Counterexample(witness) = save(
            &format!("zero-extended-mutant-{}", width.bits()),
            &a,
            &wrong,
        ) else {
            panic!("a wrong unsigned extension needs a replayed witness")
        };
        let x = witness
            .registers
            .iter()
            .find(|(reg, _)| reg.0 == 0)
            .unwrap()
            .1;
        assert_eq!(witness.before, unary_value(U::SignExtend(width), x));
        assert_eq!(witness.after, x & width.mask());
        assert_ne!(witness.before, witness.after);
        broken += 1;
    }
    assert_eq!((equal, broken), (20, 3));
    println!(
        "{equal} universal sign-extension equivalences; {broken} replayed zero-extension mutants"
    );
}

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn all_static_slices_have_universal_checks_and_replayed_offset_mutants() {
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()));
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/verification/bit-slices");
    std::fs::create_dir_all(&root).unwrap();
    let expanded = |start: u8, width: Width| {
        if start >= 64 {
            Expr::binary(B::And, r(0), c(0))
        } else {
            Expr::binary(
                B::And,
                Expr::binary(B::Shr, r(0), c(u64::from(start))),
                c(width.mask()),
            )
        }
    };
    let save = |name: &str, a: &Expr, b: &Expr| {
        let query = verify::pure_query(a, b).unwrap();
        std::fs::write(
            root.join(format!("{name}.smt2")),
            format!("{}(check-sat)\n", query.smt2()),
        )
        .unwrap();
        let verdict = solver.check_query(&query);
        std::fs::write(root.join(format!("{name}.out")), format!("{verdict:?}\n")).unwrap();
        verdict
    };
    let mut equal = 0;
    for width in WIDTHS {
        for start in 0..=255 {
            let a = Expr::unary(U::Extract { start, width }, r(0));
            assert_eq!(
                save(
                    &format!("slice-{}-{start}", width.bits()),
                    &a,
                    &expanded(start, width)
                ),
                Verdict::EquivalentUnderModel
            );
            equal += 1;
        }
    }
    let high_byte = Expr::unary(
        U::Extract {
            start: 8,
            width: Width::U8,
        },
        r(0),
    );
    let mutants = [
        (
            "masked-offset-64",
            Expr::unary(
                U::Extract {
                    start: 64,
                    width: Width::U64,
                },
                r(0),
            ),
            r(0),
        ),
        ("wrong-high-byte", high_byte.clone(), expanded(7, Width::U8)),
        (
            "signed-high-byte",
            high_byte.clone(),
            Expr::unary(U::SignExtend(Width::U8), high_byte),
        ),
    ];
    for (name, a, b) in mutants {
        let Verdict::Counterexample(w) = save(name, &a, &b) else {
            panic!("missing replayed slice witness {name}")
        };
        assert_ne!(w.before, w.after);
    }
    assert_eq!(equal, 1024);
    println!(
        "{equal} universal static-slice equivalences; 3 IR-replayed offset/signedness SAT controls"
    );
}

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn projection_rewrites_match_universal_words_and_replayed_clipping_mutants() {
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()));
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/verification/projection-rewrites");
    std::fs::create_dir_all(&root).unwrap();
    let save = |name: &str, a: &Expr, b: &Expr| {
        let query = verify::pure_query(a, b).unwrap();
        std::fs::write(
            root.join(format!("{name}.smt2")),
            format!("{}(check-sat)\n", query.smt2()),
        )
        .unwrap();
        let verdict = solver.check_query(&query);
        std::fs::write(root.join(format!("{name}.out")), format!("{verdict:?}\n")).unwrap();
        verdict
    };
    let mut proved = 0;
    for (name, before) in crate::support::projections::cases() {
        let after = nirvana::simplify::simplify(&before);
        assert_eq!(
            save(&name, &before, &after),
            Verdict::EquivalentUnderModel,
            "{name}"
        );
        proved += 1;
    }
    let slice = |start, width, value| Expr::unary(U::Extract { start, width }, value);
    for (name, before, bad) in [
        (
            "dropped-inner-clip",
            slice(0, Width::U16, slice(8, Width::U8, r(0))),
            slice(8, Width::U16, r(0)),
        ),
        (
            "dropped-sign-fill",
            slice(8, Width::U8, unary(Width::U8, r(0))),
            slice(8, Width::U8, r(0)),
        ),
        (
            "dropped-output-clip",
            Expr::binary(B::And, slice(0, Width::U8, r(0)), c(256)),
            Expr::binary(B::And, r(0), c(256)),
        ),
    ] {
        let Verdict::Counterexample(w) = save(name, &before, &bad) else {
            panic!("missing replayed {name}")
        };
        assert_ne!(w.before, w.after);
    }
    println!(
        "{proved} universal actual projection rewrites, 3 replayed clipping/sign-fill mutants"
    );
}

#[test]
#[ignore = "requires Z3; set NIRVANA_Z3"]
fn word_arithmetic_projections_preserve_full_words_and_keep_non_homomorphic_boundaries() {
    let simplify = |expr: &Expr| nirvana::simplify::word_arithmetic(expr, |_| false);
    let solver = Solver::new(std::env::var("NIRVANA_Z3").unwrap_or_else(|_| "z3".into()))
        .with_timeout(std::time::Duration::from_secs(3));
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/verification/word-arithmetic-projections");
    std::fs::create_dir_all(&root).unwrap();
    let save = |name: &str, a: &Expr, z: &Expr| {
        let query = verify::pure_query(a, z).unwrap();
        std::fs::write(
            root.join(format!("{name}.smt2")),
            format!("{}(check-sat)\n", query.smt2()),
        )
        .unwrap();
        let verdict = solver.check_query(&query);
        std::fs::write(root.join(format!("{name}.out")), format!("{verdict:?}\n")).unwrap();
        verdict
    };
    let mut proved = 0;
    for (name, before) in crate::support::projections::word_cases() {
        let after = simplify(&before);
        assert_ne!(
            before, after,
            "candidate must exercise the implementation: {name}"
        );
        assert_eq!(
            save(&name, &before, &after),
            Verdict::EquivalentUnderModel,
            "{name}"
        );
        proved += 1;
    }
    let mut broken = 0;
    for width in [Width::U8, Width::U16, Width::U32] {
        let clip = |v| Expr::binary(B::And, v, c(width.mask()));
        for (name, op, argument) in [
            ("logical-right", B::Shr, c(1)),
            ("arithmetic-right", B::AShr, c(1)),
            ("high-product", B::UMulHigh, c(1 << 63)),
            ("division", B::UDiv, c(2)),
            ("comparison", B::Ult, r(1)),
        ] {
            let before = clip(Expr::binary(op, clip(r(0)), argument.clone()));
            assert_eq!(simplify(&before), before);
            let bad = clip(Expr::binary(op, r(0), argument));
            let Verdict::Counterexample(w) =
                save(&format!("wrong-{}-{name}", width.bits()), &before, &bad)
            else {
                panic!("missing {name} counterexample")
            };
            assert_ne!(w.before, w.after);
            broken += 1;
        }
        if width != Width::U32 {
            let wider = if width == Width::U8 {
                Width::U16
            } else {
                Width::U32
            };
            let before = unary(wider, unary(width, r(0)));
            // A wider observer still needs the narrower sign fill.
            assert_eq!(nirvana::simplify::simplify(&before), unary(width, r(0)));
            assert!(matches!(
                save(
                    &format!("wrong-widen-{}", width.bits()),
                    &before,
                    &unary(wider, r(0))
                ),
                Verdict::Counterexample(_)
            ));
            broken += 1;
        }
    }
    assert_eq!((proved, broken), (243, 17));
    std::fs::write(
        root.join("result.json"),
        format!("{{\"model\":\"pure-u64-v1\",\"unsat\":{proved},\"sat_replayed\":{broken}}}\n"),
    )
    .unwrap();
}
