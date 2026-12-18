use super::*;
use crate::model::ir::IrInstruction;

fn example() -> Program {
    let ins = |address, assignments, control| IrInstruction {
        address,
        size: 1,
        assignments,
        control,
    };
    let set = |id, value| Assignment {
        destination: Reg(id).into(),
        value,
    };
    Program::new(
        0,
        5,
        vec![
            ins(0, vec![set(1, Expr::Const(1))], Control::Jump(1)),
            ins(
                1,
                vec![],
                Control::Branch {
                    condition: Expr::Register(Reg(0)),
                    target: 3,
                },
            ),
            ins(2, vec![set(2, Expr::Const(4))], Control::Jump(1)),
            ins(
                3,
                vec![],
                Control::Return(Expr::load(Expr::Register(Reg(2)), Width::U8)),
            ),
            ins(4, vec![], Control::Return(Expr::Const(5))),
        ],
    )
    .unwrap()
}

#[test]
fn slot_projection_tracks_aliased_registers_memory_reads_and_loop_exits() {
    let p = example();
    let b = |address| p.cfg().block_at(address).unwrap();
    let both = dead_on_entry(&p, &BTreeMap::from([(1, 8), (2, 8)])).unwrap();
    assert_eq!(both, BTreeSet::from([b(0), b(2)]));
    let distinct = dead_on_entry(&p, &BTreeMap::from([(1, 8), (2, 6)])).unwrap();
    assert_eq!(distinct, BTreeSet::from([b(2)]));
    assert!(dead_on_entry(&p, &BTreeMap::from([(5, 1)])).is_none());
    // The unreachable block cannot be used as a dead-state witness.
    assert!(!both.contains(&b(4)));
}

// The observed layout is intentionally different from the large ELF's.
const BODY: &str = "        input_remaining = read32(input_stream + 16);
        if (input_remaining == 0) goto bb3;
        input_cursor = read64(input_stream + 32);
        bit_buffer = read32(state_base + 20);
        buffered_bits += (uint64_t)8;
        input_byte = read8(input_cursor);
        write32(state_base + 16, buffered_bits);
        write32(state_base + 20, ((uint64_t)bit_buffer << 8) | input_byte);
        consumed_low_addr = input_stream + 44;
        consumed_low = read32(consumed_low_addr) + 1;
        write32(consumed_low_addr, consumed_low);
        write64(input_stream + 32, input_cursor + 1);
        write32(input_stream + 16, (uint64_t)input_remaining - 1);
        if (consumed_low == 0) {
            consumed_high_addr = input_stream + 48;
            consumed_high = read32(consumed_high_addr);
            write32(consumed_high_addr, (uint64_t)consumed_high + 1);
        }
";

#[test]
fn keep_reload_and_exit_at_each_caller_and_share_only_equal_bodies() {
    let p = example();
    let b = |address| p.cfg().block_at(address).unwrap();
    let mut code = String::from("#include <stdint.h>\nuint64_t nirvana_readable(void) {\n");
    for (name, ty) in SCRATCH {
        writeln!(code, "    {ty} {name};").unwrap();
    }
    let mut bodies = Bodies::default();
    for i in 0..3 {
        code.push_str("    while (buffered_bits < 8) {\n");
        bodies.start(b(0), &[Event::Block(b(0)), Event::Block(b(1))], code.len());
        if i == 0 {
            writeln!(code, "        {STREAM}").unwrap();
        }
        code.push_str(&match i {
            0 => BODY.to_owned(),
            1 => BODY.replace("bb3", "bb2"),
            _ => BODY.replace("state_base + 20", "state_base + 24"),
        });
        bodies.end(b(0), code.len());
        code.push_str("    }\n");
    }
    let all = BTreeSet::from([b(0), b(1), b(2), b(3)]);
    let result = bodies
        .replace(&code, &all, &Labels::default(), None)
        .unwrap();
    assert_eq!(result.matches("static inline int refill_byte(").count(), 1);
    assert_eq!(result.matches("!refill_byte(").count(), 2);
    assert_eq!(result.matches(STREAM).count(), 1);
    for label in ["bb2", "bb3"] {
        assert!(result.contains(&format!("&buffered_bits)) goto {label};")));
    }
    assert!(result.contains("bit_buffer = read32(state_base + 24);"));
    assert!(result.contains("    uint64_t input_cursor;"));
    for id in &all {
        let mut dead = all.clone();
        dead.remove(id);
        assert!(
            bodies
                .replace(&code, &dead, &Labels::default(), None)
                .is_none()
        );
    }
    let equal = code.replace("state_base + 24", "state_base + 20");
    let result = bodies
        .replace(&equal, &all, &Labels::default(), None)
        .unwrap();
    assert_eq!(result.matches("!refill_byte(").count(), 3);
    assert!(!result.contains("    uint64_t input_cursor;"));
}

#[test]
fn no_unexpected_entries_operands_or_destinations() {
    let exits = BTreeSet::from([String::from("bb3")]);
    for (from, to) in [
        ("bb3", "bb4"),
        ("input_cursor = read64", "input_stream = read64"),
        ("input_cursor = read64", "bb4: input_cursor = read64"),
        ("read8(input_cursor)", "read8(input_cursor + foreign)"),
        ("read8(input_cursor)", "operation(input_cursor)"),
        ("input_remaining == 0", "input_remaining != 0"),
        ("bit_buffer = read32", "goto bb3; bit_buffer = read32"),
        (
            "    consumed_high_addr =",
            "    continue;\n    consumed_high_addr =",
        ),
        (
            "    consumed_high_addr =",
            "    break;\n    consumed_high_addr =",
        ),
    ] {
        let text = BODY.replace(from, to);
        assert_ne!(text, BODY);
        assert!(
            site(&text, 0..text.len(), &exits).is_none(),
            "{from} -> {to}"
        );
    }
}

#[test]
fn repeat_preserves_cached_stream_and_requires_exact_signed_guards_and_dead_storage() {
    let p = example();
    let b = |address| p.cfg().block_at(address).unwrap();
    let mut code = String::from("#include <stdint.h>\nuint64_t nirvana_readable(void) {\n");
    for (name, ty) in SCRATCH {
        writeln!(code, "    {ty} {name};").unwrap();
    }
    let mut bodies = Bodies::default();
    for i in 0..16 {
        let guard = match i {
            1 => "nirvana_signed32(bit_width) > nirvana_signed32(buffered_bits)",
            2 => "nirvana_signed32(buffered_bits) <= 0",
            3 => "nirvana_signed32(buffered_bits) <= 31",
            4 => "nirvana_signed32(buffered_bits) <= 32",
            5 => "nirvana_signed32(buffered_bits) < 7",
            6 => "nirvana_signed32(buffered_bits) <= 07",
            7 => "nirvana_signed32(buffered_bits) <= -1",
            8 => "nirvana_signed32(bit_width) >= nirvana_signed32(buffered_bits)",
            _ => "nirvana_signed32(buffered_bits) <= 7",
        };
        writeln!(code, "    while ({guard}) {{").unwrap();
        bodies.start(b(0), &[Event::Block(b(0)), Event::Block(b(1))], code.len());
        if i != 0 {
            writeln!(code, "        {STREAM}").unwrap();
        }
        code.push_str(BODY);
        bodies.end(b(0), code.len());
        code.push_str("    }\n");
    }
    let all = BTreeSet::from([b(0), b(1), b(3)]);
    let render = |proof: &repeat::Proof| {
        bodies
            .replace(&code, &all, &Labels::default(), Some(proof))
            .unwrap()
    };
    let mut proof = repeat::Proof {
        dead: all.clone(),
        exits: BTreeSet::from(["bb3".into()]),
        dynamic: true,
        after_loops: BTreeMap::new(),
    };
    let result = render(&proof);
    assert_eq!(result.matches("!ensure_bits(").count(), 10);
    assert_eq!(result.matches("!refill_byte(").count(), 7);
    assert_eq!(result.matches(STREAM).count(), 6);
    for (arg, count) in [("bit_width", 1), ("1", 1), ("32", 1), ("8", 7)] {
        let call = format!("if (!ensure_bits(m, state_base, &buffered_bits, {arg})) goto bb3;");
        assert_eq!(result.matches(&call).count(), count);
    }
    proof.after_loops.insert(b(0), "bb2".into());
    assert_eq!(render(&proof), result);
    proof.after_loops.insert(b(0), "bb3".into());
    let breaks = render(&proof);
    assert_eq!(breaks.matches(")) break;").count(), 10);
    assert_eq!(breaks.matches(")) goto bb3;").count(), 6);
    proof.dynamic = false;
    let fixed = render(&proof);
    assert_eq!(fixed.matches("!ensure_bits(").count(), 9);
    assert!(fixed.contains("while (nirvana_signed32(bit_width) >"));
    proof.dead.remove(&b(0));
    assert!(!render(&proof).contains("ensure_bits"));
    proof.dead.insert(b(0));
    proof.exits.clear();
    assert!(!render(&proof).contains("ensure_bits"));
}
