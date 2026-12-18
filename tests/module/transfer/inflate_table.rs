//! zlib's Huffman decoding tables. The reference uses native pointers and
//! reports a table index. No host pointer is supplied to the guest.
use super::zlib::{zlib_module, zlib_oracle};
use super::*;

fn samples() -> Vec<(u64, u32, Vec<u16>)> {
    let mut cases = Vec::new();
    for (kind, default_bits, count) in [(0, 7, 19), (1, 9, 288), (2, 6, 32)] {
        // Empty, single-symbol, complete, over-subscribed and incomplete trees.
        for lengths in [
            vec![],
            vec![0; count],
            vec![1],
            vec![1, 1],
            vec![1, 1, 1],
            vec![1, 2],
            vec![2, 2, 2],
            vec![2, 2, 2, 2],
            vec![1, 2, 3, 3],
            vec![3, 0, 3, 1, 2],
            vec![0, 2, 0, 3, 3, 2, 2],
        ] {
            cases.push((kind, default_bits, lengths));
        }
        // A complete tree with one long path, tried in both symbol orders.
        // Root widths may need to be clamped or exhaust the table allocation.
        let depth = if kind == 0 { 7 } else { 15 };
        let mut spine: Vec<u16> = (1..=depth).collect();
        spine.push(depth);
        for bits in [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15] {
            cases.push((kind, bits, spine.clone()));
            cases.push((kind, bits, spine.iter().rev().copied().collect()));
        }
    }
    // Fixed DEFLATE literal/length and distance tables include reserved symbols.
    for bits in [5, 7, 8, 9, 10, 15] {
        let fixed = [[8; 144].as_slice(), &[9; 112], &[7; 24], &[8; 8]].concat();
        cases.push((1, bits, fixed));
    }
    for symbol in 0..=6 {
        let mut sparse = vec![0; 288];
        sparse[symbol] = 1;
        sparse[256 + symbol] = 1;
        cases.push((1, 9, sparse));
    }
    for bits in [1, 3, 5, 7] {
        cases.push((2, bits, vec![5; 32]));
    }
    // Over-subscribe at depth two, then end a short subtable before
    // reaching the longest codes. Finally fill two 64-entry subtables:
    // 640 entries exceed the distance-table cap but fit a lengths table.
    cases.push((1, 2, vec![2; 5]));
    cases.push((1, 2, vec![2, 2, 3, 3, 4, 4, 5, 5, 5, 5]));
    // One length-3 code leaves room for two length-4 codes. Stop
    // growing that subtable after another level, before length 5.
    cases.push((1, 2, vec![2, 2, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]));
    let mut wide: Vec<u16> = (1..=8).collect();
    wide.extend([15; 128]);
    cases.push((1, 9, wide));
    cases
}

#[test]
#[ignore = "requires pinned zlib ELF and archive; see docs/evaluation.md"]
fn inflate_table_matches_the_native_decoder_on_success_and_both_errors() {
    const LENGTHS: usize = 64;
    const WORK: usize = 768;
    const TABLE: usize = 1536;
    const WORK_SIZE: usize = 288 * 2;
    const TABLE_SIZE: usize = 1444 * 4;
    let scratch = native::Scratch::new();
    let original = zlib_oracle(&scratch.0, &["inftrees.c"], "inflate-table.c");
    let m = zlib_module("inflate_table");
    let resume = resumable(&m, &scratch.0, false);
    let reader = region(&m, &scratch.0);
    let mut counts = [0; 3];
    let mut coverage = Coverage::default();
    let mut exits = BTreeSet::new();
    let mut partial = 0;
    for (kind, bits, lengths) in samples() {
        assert!(lengths.iter().all(|&x| x <= 15));
        let name = format!("type={kind} bits={bits} lengths={lengths:?}");
        let bytes: Vec<u8> = lengths.iter().flat_map(|x| x.to_le_bytes()).collect();
        let count = lengths.len() as u64;
        let oracle = run(&original, &wire(&[kind, count, bits.into()], &bytes));
        assert_eq!(oracle.len(), 24 + WORK_SIZE + TABLE_SIZE);
        let word = |i: usize| u64::from_le_bytes(oracle[i * 8..i * 8 + 8].try_into().unwrap());
        let (status, width, used) = (word(0) as i32, word(1) as u32, word(2));
        assert!((-1..=1).contains(&status) && width <= 15 && used <= 1444);
        counts[(status + 1) as usize] += 1;
        let (work, table) = oracle[24..].split_at(WORK_SIZE);
        partial += usize::from(status == 1 && table.iter().any(|b| *b != 0xa5));

        let mut regs = m.initial_registers();
        let base = regs[4] - 32768;
        regs[7] = kind;
        regs[6] = base + LENGTHS as u64;
        regs[2] = count;
        regs[1] = base;
        regs[8] = base + 16;
        regs[9] = base + WORK as u64;
        for save in [3, 5, 12, 13, 14, 15] {
            regs[save] = 0x9898_0000_0000_0000 + save as u64;
        }
        let table_base = base + TABLE as u64;
        let offset = m.image.memory_offset(base, 8192).unwrap();
        let mut ram = m.image.memory.clone();
        let arena = &mut ram[offset..offset + 8192];
        arena.fill(0xa5);
        arena[..8].copy_from_slice(&table_base.to_le_bytes());
        arena[16..20].copy_from_slice(&bits.to_le_bytes());
        arena[LENGTHS..LENGTHS + bytes.len()].copy_from_slice(&bytes);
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
        let Status::Returned(rax) = report.status else {
            panic!("{name}: {:?}", report.status);
        };
        assert_eq!(rax as i32, status, "{name}");
        for save in [3, 5, 12, 13, 14, 15] {
            assert_eq!(report.state.registers[save], regs[save], "{name}");
        }
        let expected = &mut ram[offset..offset + 8192];
        expected[..8].copy_from_slice(&(table_base + 4 * used).to_le_bytes());
        expected[16..20].copy_from_slice(&width.to_le_bytes());
        expected[WORK..WORK + WORK_SIZE].copy_from_slice(work);
        expected[TABLE..TABLE + TABLE_SIZE].copy_from_slice(table);
        let stack = m.image.memory_offset(regs[4] - 256, 256).unwrap();
        let memory = &report.state.memory;
        if let Some(i) = (0..stack)
            .chain(stack + 256..ram.len())
            .find(|&i| ram[i] != memory[i])
        {
            panic!(
                "{name}: unexpected byte at RAM offset {i:#x}, expected {}, got {}",
                ram[i], memory[i]
            );
        }
        let ret = *report.state.trace.last().unwrap();
        exits.insert(ret);
        coverage.record(&report);
        check_resumed(&report, &resume, &[], &input, &name);
        check_region(&reader, &input, &name, ret, Some(rax), memory);
    }
    assert_eq!(counts, [11, 77, 32]);
    assert_eq!(partial, 24);
    assert_eq!(exits.len(), 1);
    coverage.check(&m, 336, 39);
    eprintln!("inflate_table: {counts:?} at -1/0/1, {partial} partial tables, RETs {exits:x?}");
}
