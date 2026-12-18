use super::*;
use crate::model::ir::{Assignment, Width};

fn sample(read: usize) -> ReducedFunction {
    let at = |n| Expr::Register(Reg(n));
    let set = |n, value| Assignment {
        destination: Reg(n).into(),
        value,
    };
    // The temporary IDs are sparse and out of order. The lower registers
    // keep their ABI positions, including holes in the live inputs.
    ReducedFunction {
        program: Program::new(
            0,
            10001,
            vec![IrInstruction {
                address: 0,
                size: 1,
                assignments: vec![
                    set(10000, Expr::load(at(7), Width::U8)),
                    set(8463, Expr::select(at(2), at(read), at(1))),
                    Assignment {
                        destination: Place::Memory {
                            address: at(7),
                            width: Width::U8,
                        },
                        value: at(8463),
                    },
                ],
                control: Control::Return(at(8463)),
            }],
        )
        .unwrap(),
        original_register_count: 8,
        parameters: vec![Reg(1), Reg(2), Reg(7)],
        stats: ReductionStats {
            original_assignments: 3,
            reduced_assignments: 3,
            fresh_values: 9993,
            passes: 1,
        },
    }
}

#[test]
fn reclaim_only_unused_temporaries_and_preserve_inputs_effects_and_faults() {
    let original = sample(10000);
    let mut dense = original.clone();
    dense.compact_temporaries();
    assert_eq!(dense.parameters(), original.parameters());
    assert_eq!(dense.program().register_count(), 10);
    assert_eq!(dense.stats().fresh_values, 2);
    for predicate in [0, 1] {
        for address in [31, 32, 33] {
            let mut regs = vec![0; 8];
            regs[1] = 0x1234;
            regs[2] = predicate;
            regs[7] = address;
            for steps in [0, 1] {
                let run = |f: &ReducedFunction| {
                    let mut args = regs.clone();
                    args.resize(f.program().register_count(), u64::MAX);
                    let r = f
                        .program()
                        .run_with_memory(&args, 32, &[0xab], steps)
                        .unwrap();
                    (
                        r.status,
                        r.state.memory,
                        r.state.trace,
                        r.state.registers[..8].to_vec(),
                    )
                };
                assert_eq!(run(&original), run(&dense));
            }
        }
    }
    let mut dangling = sample(9876);
    dangling.compact_temporaries();
    assert_eq!(dangling.program().register_count(), 10001);
}
