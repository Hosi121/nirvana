//! Independent byte and control oracle for the pinned development ELF.
//! No Lua source or symbols beyond the chosen entry are supplied to recovery.
use crate::support::{module_fixture as fixture, native};
use nirvana::{
    ir::AccessKind,
    linked_elf::LinkedOptions,
    module_ir::{self, Limits, Module, RejectImports, Status},
};

fn lua() -> Module {
    let path = std::env::var_os("NIRVANA_LUA_ELF").expect("set NIRVANA_LUA_ELF");
    let m = module_ir::lift_elf(
        &std::fs::read(path).unwrap(),
        "genlink",
        LinkedOptions {
            load_bias: 0x10000,
            stack_size: 4096,
        },
    )
    .unwrap();
    assert_eq!(m.program.entry(), 0x25ad0);
    m
}

fn offset(tag: u8) -> Option<u64> {
    match tag {
        5 => Some(48),
        6 | 38 => Some(16),
        7 => Some(32),
        8 => Some(72),
        10 => Some(120),
        _ => None,
    }
}

#[test]
#[ignore = "requires pinned Lua 5.4.7 ELF; see docs/evaluation.md"]
fn lua_table_state_and_resume() {
    let m = lua();
    let scratch = native::Scratch::new();
    let obj = fixture::state_address(&m);
    let mut initial = m.initial_registers();
    initial[6] = obj;
    // The two argument bases coincide. The tag and flags occupy bytes 8,9.
    let case = |tag: u8, age: u8| fixture::Case {
        input: [
            0x1234,
            u64::from_le_bytes([tag, age | 0xb8, 0, 0, 0, 0, 0, 0]),
            1,
            2,
        ],
        pc: m.program.entry(),
        budget: 64,
        patch: Some((obj + 144, 0xdead_beef, 8)),
    };
    let mut counts = [0; 3];
    for tag in 0..=255 {
        for age in 0..8 {
            let (r, mut expected) =
                fixture::prepare_with_state(&m, &case(tag, age), Some(&initial));
            let report = m
                .program
                .run(
                    &r,
                    m.image.memory_base,
                    &expected,
                    Limits {
                        instructions: 64,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            let flags = m.image.memory_offset(obj + 9, 1).unwrap();
            match (age, offset(tag)) {
                (5, None) => {
                    assert!(
                        matches!(report.status,Status::Fault(f) if f.address==0 && f.access==AccessKind::Write && f.width==8)
                    );
                    counts[1] += 1;
                }
                (5, Some(_)) if tag == 10 && report.status == Status::UnknownTarget(0x25b47) => {
                    counts[2] += 1
                }
                (5, Some(field)) => {
                    let link = m.image.memory_offset(obj + field, 8).unwrap();
                    let head = m.image.memory_offset(obj + 144, 8).unwrap();
                    expected.copy_within(head..head + 8, link);
                    expected[head..head + 8].copy_from_slice(&obj.to_le_bytes());
                    expected[flags] &= 0xc7;
                    assert!(matches!(report.status, Status::Returned(_)));
                    counts[0] += 1;
                }
                _ => {
                    if age == 6 {
                        expected[flags] ^= 2;
                    }
                    assert!(matches!(report.status, Status::Returned(_)));
                    counts[0] += 1;
                }
            }
            assert!(report.state.memory == expected, "tag {tag} age {age}");
        }
    }
    println!("normal, cold fault, missing: {counts:?}");
    assert_eq!(counts, [1797, 250, 1]);

    let mut cases: Vec<_> = [0, 5, 6, 7, 8, 9, 10, 38, 255]
        .into_iter()
        .map(|t| case(t, 5))
        .collect();
    cases.extend((0..=26).map(|budget| fixture::Case {
        budget,
        ..case(10, 5)
    }));
    cases.extend([case(10, 6), case(10, 0)]);
    let rows: Vec<_> = cases
        .iter()
        .map(|c| fixture::expected_with_state(&m, c, Some(&initial)).0)
        .collect();
    assert_eq!(
        fixture::check_generated_with_state(
            &m,
            &cases,
            &rows,
            &scratch.0,
            true,
            &[64],
            Some(&initial)
        ),
        cases.len() * 6
    );
}
