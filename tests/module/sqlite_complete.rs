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

#[test]
#[ignore = "requires pinned SQLite ELF; see docs/evaluation.md"]
fn sqlite_complete_result_and_memory() {
    use crate::support::{module_fixture, native};
    use nirvana::module_ir::{Limits, RejectImports, Status};
    use std::fmt::Write;

    let m = sqlite();
    let c = nirvana::codegen::module_region::recover(&m)
        .unwrap()
        .emit_result()
        .unwrap();
    let body = c
        .code
        .split_once("struct nirvana_result nirvana_readable(")
        .unwrap()
        .1;
    assert!(body.contains("    for (;;) {") && body.contains("        for (;;) {"));
    assert!(body.contains("* 8 + 1205248 + "));
    assert!(body.contains(".rax = 0}") && body.contains(" == 1}"));

    let base = m.image.memory_base;
    let mut regs = m.initial_registers();
    regs[7] = module_fixture::state_address(&m);
    let saved = [15, 14, 13, 12, 5, 3];
    for reg in saved {
        regs[reg] = 0xa500 + reg as u64;
    }
    let args = c
        .parameters
        .iter()
        .map(|r| regs[r.0].to_string())
        .collect::<Vec<_>>()
        .join(",");
    let input = m.image.memory_offset(regs[7], 128).unwrap();
    let stack = m.image.memory_offset(regs[4], 8).unwrap();
    let mut harness = format!(
        r#"
#include <stdio.h>
#include <string.h>
#include <assert.h>
#define SIZE {size}
static unsigned char start[SIZE], expected[SIZE], observed[SIZE];
static void check(const char *sql, uint64_t pc, uint64_t answer) {{
    memcpy(expected,start,SIZE);
    memcpy(expected+{input},sql,strlen(sql)+1);
    memcpy(observed,expected,SIZE);
    if(*sql) {{
        const uint64_t pushed[]={{0xa503,0xa505,0xa50c,0xa50d,0xa50e,0xa50f}};
        memcpy(expected+{stack}-sizeof pushed,pushed,sizeof pushed);
    }}
    struct nirvana_result r=nirvana_readable({args},observed,{base},SIZE);
    assert(r.returned && r.pc==pc && r.rax==answer);
    assert(memcmp(observed,expected,SIZE)==0);
}}
int main(void) {{
    assert(fread(start,1,SIZE,stdin)==SIZE);
"#,
        size = m.image.memory.len()
    );
    // Independent expected results, including every dispatch arm, empty
    // input, all three RET sites and the trigger end-state sequence.
    const END: u64 = 0x5d627;
    const UNCLOSED: u64 = 0x5d755;
    for (sql, pc, answer) in [
        ("", 0x5da82, 0),
        (" ", END, 0),
        (";", END, 1),
        ("select 1", END, 0),
        ("select ';'", END, 0),
        ("select ';';", END, 1),
        ("select 'a'';b';", END, 1),
        ("select ';", UNCLOSED, 0),
        ("'", UNCLOSED, 0),
        ("select \";\";", END, 1),
        ("select \";", UNCLOSED, 0),
        ("select `;`;", END, 1),
        ("select [;];", END, 1),
        ("select [;", UNCLOSED, 0),
        ("select 3-1/2; -- tail", END, 1),
        ("-- ;\nselect 1", END, 0),
        ("select 1 /* ; */", END, 0),
        ("select 1; /* ; */", END, 1),
        ("select 1; /*", UNCLOSED, 0),
        ("select 1; select 2", END, 0),
        ("create trigger t begin select 1;", END, 0),
        ("CREATE TEMP TRIGGER t BEGIN SELECT 1; END;", END, 1),
        ("explain create trigger t begin select 1; end", END, 0),
    ] {
        let mut expected = m.image.memory.clone();
        expected[input..input + sql.len()].copy_from_slice(sql.as_bytes());
        expected[input + sql.len()] = 0;
        let report = m
            .program
            .run(
                &regs,
                base,
                &expected,
                Limits {
                    instructions: 8192,
                    imports: 0,
                },
                &mut RejectImports,
            )
            .unwrap();
        assert_eq!(report.status, Status::Returned(answer), "{sql:?}");
        if !sql.is_empty() {
            for (i, reg) in saved.into_iter().enumerate() {
                let offset = stack - 8 * (i + 1);
                expected[offset..offset + 8].copy_from_slice(&regs[reg].to_le_bytes());
            }
        }
        assert!(report.state.memory == expected, "{sql:?}");
        writeln!(harness, "    check({sql:?},{pc},{answer});").unwrap();
    }
    harness.push_str("}\n");
    let scratch = native::Scratch::new();
    let src = scratch.0.join("complete.c");
    std::fs::write(&src, c.code + &harness).unwrap();
    super::module_region_source::check_region(&src, &scratch.0.join("complete"), &m);
}
