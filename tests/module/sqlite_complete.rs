//! Pinned SQLite 3.46.1 development input, built as in large-module-entries-v2.
//! Table coordinates are independently read from the linked image.
use nirvana::{
    linked_elf::LinkedOptions,
    module_ir::{self, Module},
};

fn sqlite() -> Module {
    let path = std::env::var_os("NIRVANA_SQLITE_ELF").expect("set NIRVANA_SQLITE_ELF");
    let m = module_ir::lift_elf(
        &std::fs::read(path).unwrap(),
        "sqlite3_complete",
        LinkedOptions {
            load_bias: 0x10000,
            stack_size: 4096,
        },
    )
    .unwrap();
    assert_eq!(m.program.entry(), 0x5d550);
    m
}

#[test]
#[ignore = "requires pinned SQLite ELF; see docs/evaluation.md"]
fn sqlite_complete_jump_table() {
    let m = sqlite();
    let [table] = m.jump_tables.as_slice() else {
        panic!("expected one jump table")
    };
    assert_eq!(table.branch, 0x5d5ca);
    assert_eq!(table.table, 0x1245a4);
    assert_eq!(table.bias, table.table);
    assert!(table.signed);
    assert_eq!(table.width.bytes(), 4);
    assert_eq!(table.entry_limit_hint, Some(26));
    assert_eq!(table.entries.len(), 26);
    for (k, entry) in table.entries.iter().enumerate() {
        assert_eq!(entry.address, table.table + k as u64 * 4);
        let expected = match k as u8 + b'"' {
            b'"' | b'\'' => 0x5d630,
            b'-' => 0x5d6c0,
            b'/' => 0x5d668,
            b';' => 0x5d708,
            _ => 0x5d5e0,
        };
        assert_eq!(entry.target, expected, "slot {k}");
    }
    assert_eq!(m.jump_table_context_limits, [table.branch]);
    let region = nirvana::codegen::module_region::recover(&m).unwrap();
    assert_eq!(
        region.guards()[&table.branch],
        [0x5d5e0, 0x5d630, 0x5d668, 0x5d6c0, 0x5d708]
    );
}
