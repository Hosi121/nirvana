//! Name the offset and the progressively extended code after storage
//! allocation. Transparent copies can join the one-bit and variable-width
//! paths. Every writer to the resulting C local must still be compatible.
use super::*;

type Map = BTreeMap<usize, String>;

struct Group<'a> {
    names: &'a Map,
    offset: &'a str,
    bits: &'a str,
}

impl<'a> Group<'a> {
    fn unique(program: &Program, names: &'a Map) -> Option<Self> {
        let mut slots = None;
        for a in program.instructions().iter().flat_map(|i| &i.assignments) {
            let Place::Register(dest) = a.destination else {
                continue;
            };
            let Some(Slice {
                word,
                offset,
                mask: Mask::Dynamic(width),
            }) = Slice::recognize(&a.value)
            else {
                continue;
            };
            if names.get(&word.0)?.as_str() != "bit_buffer"
                || names.get(&width.0)?.as_str() != "bit_width"
            {
                continue;
            }
            let pair = (names.get(&offset.0)?.as_str(), names.get(&dest.0)?.as_str());
            if pair.0 == pair.1 || slots.replace(pair).is_some_and(|s| s != pair) {
                return None;
            }
        }
        let (offset, bits) = slots?;
        Some(Self {
            names,
            offset,
            bits,
        })
    }

    fn slot(&self, expr: &Expr) -> Option<&'a str> {
        let Register(reg) = expr else { return None };
        Some(self.names.get(&reg.0)?.as_str())
    }

    fn slice(&self, expr: &Expr) -> Option<Mask> {
        let s = Slice::recognize(expr)?;
        if self.names.get(&s.word.0)? != "bit_buffer" || self.names.get(&s.offset.0)? != self.offset
        {
            return None;
        }
        Some(s.mask)
    }

    fn delta(&self, expr: &Expr) -> bool {
        let Binary(Sub, x, y) = low_word(expr) else {
            return false;
        };
        self.slot(x) == Some("buffered_bits")
            && (**y == Const(1) || self.slot(y) == Some("bit_width"))
    }

    fn extends(&self, expr: &Expr, singles: &BTreeSet<&str>) -> bool {
        let Binary(BinaryOp::Or, x, y) = low_word(expr) else {
            return false;
        };
        [(&**x, &**y), (&**y, &**x)]
            .into_iter()
            .any(|(twice, bit)| {
                let old = match low_word(twice) {
                    Binary(BinaryOp::Mul, old, n) if **n == Const(2) => old,
                    Binary(Shl, old, n) if **n == Const(1) => old,
                    _ => return false,
                };
                self.slot(old) == Some(self.bits)
                    && self.slot(bit).is_some_and(|n| singles.contains(n))
            })
    }

    fn validate(&self, program: &Program) -> Option<bool> {
        let mut extended = false;
        let mut variable = false;
        let mut clean = true;
        for block in program.cfg().blocks() {
            // A byte slot can also hold unrelated values. Only the last
            // local definition in this same block may witness one bit.
            let mut singles = BTreeSet::new();
            for a in program.instructions()[block.instructions.clone()]
                .iter()
                .flat_map(|i| &i.assignments)
            {
                let Place::Register(dest) = a.destination else {
                    continue;
                };
                let Some(name) = self.names.get(&dest.0).map(String::as_str) else {
                    continue;
                };
                if self.slot(&a.value) == Some(name) {
                    continue;
                }
                if name == self.offset {
                    if !self.delta(&a.value) {
                        return None;
                    }
                    variable |= matches!(low_word(&a.value), Binary(Sub, _, y) if matches!(**y, Register(_)));
                } else if name == self.bits {
                    match self.slice(&a.value) {
                        Some(Mask::Dynamic(n)) if self.names.get(&n.0)? == "bit_width" => {}
                        // A reset or word reload may initialize a partially
                        // read code. Neither counts as extraction evidence.
                        _ if a.value == Const(0) => {}
                        _ if matches!(
                            a.value,
                            Expr::Load {
                                width: Width::U32,
                                ..
                            }
                        ) => {}
                        _ if self.extends(&a.value, &singles) => extended = true,
                        _ => clean = false,
                    }
                }
                singles.remove(name);
                if self.slice(&a.value) == Some(Mask::Low(1)) {
                    singles.insert(name);
                }
            }
        }
        variable.then_some(extended && clean)
    }
}

fn rename(locals: &mut [LocalValue], names: &mut Map, old: &str, new: &str) -> Option<()> {
    if !late_names::anonymous(old) || names.values().any(|s| s == new) {
        return None;
    }
    let local = locals.iter_mut().find(|l| l.name == old)?;
    if local.width != Width::U32
        || local.role.is_some()
        || local.signed_width.is_some()
        || local.address_width.is_some()
        || names.values().filter(|s| *s == old).count() != local.registers.len()
        || !local
            .registers
            .iter()
            .all(|r| names.get(&r.0) == Some(&local.name))
    {
        return None;
    }
    local.name = new.into();
    for r in &local.registers {
        names.insert(r.0, new.into());
    }
    Some(())
}

pub(in crate::codegen::readable) fn annotate(
    program: &Program,
    locals: &mut [LocalValue],
    names: &mut Map,
) -> Option<()> {
    if program.register_count() > 4096 || !names.values().any(|n| n == "bit_width") {
        return None;
    }
    let group = Group::unique(program, names)?;
    let bits = group.validate(program)?.then(|| group.bits.to_owned());
    let offset = group.offset.to_owned();
    if offset != "bit_offset" {
        rename(locals, names, &offset, "bit_offset")?;
    }
    if let Some(bits) = bits {
        let _ = rename(locals, names, &bits, "code_bits");
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::IrInstruction;
    use BinaryOp::{Mul, Or};
    use Width::U32;
    fn setup() -> (Vec<Assignment>, Vec<LocalValue>, Map) {
        let b = Expr::binary;
        let r = |i| Register(Reg(i));
        let count = |i| b(And, r(i), Const(31));
        let shift = |i| b(Shr, r(0), count(i));
        let mask = b(Sub, b(Shl, Const(1), count(2)), Const(1));
        let set = |i, value| Assignment {
            destination: Reg(i).into(),
            value,
        };
        let code = vec![
            set(4, Expr::load(r(7), U32)),
            set(3, b(Sub, r(1), r(2))),
            set(4, b(And, shift(3), mask)),
            set(5, b(Sub, r(1), Const(1))),
            set(3, r(5)),
            set(6, b(And, shift(3), Const(1))),
            set(4, b(Or, b(Mul, r(4), Const(2)), r(6))),
        ];
        let locals = [(vec![Reg(3), Reg(5)], "value0"), (vec![Reg(4)], "value1")]
            .into_iter()
            .map(|(registers, name)| LocalValue {
                register: registers[0],
                registers,
                name: name.into(),
                width: U32,
                signed_width: None,
                address_width: None,
                role: None,
            })
            .collect();
        let names = [
            "bit_buffer",
            "buffered_bits",
            "bit_width",
            "value0",
            "value1",
            "value0",
            "value2",
            "bit_state",
        ]
        .into_iter()
        .enumerate()
        .map(|(i, n)| (i, n.into()))
        .collect();
        (code, locals, names)
    }

    #[test]
    fn coalesced_copies_must_have_uniform_writers_and_fresh_single_bits() {
        let run =
            |(assignments, mut locals, mut names): (Vec<Assignment>, Vec<LocalValue>, Map)| {
                let prog = Program::new(
                    0,
                    8,
                    vec![IrInstruction {
                        address: 0,
                        size: 1,
                        assignments,
                        control: Control::Return(Register(Reg(4))),
                    }],
                )
                .unwrap();
                let _ = annotate(&prog, &mut locals, &mut names);
                assert_eq!(locals[0].name, names[&3]);
                assert_eq!(locals[0].name, names[&5]);
                assert_eq!(locals[1].name, names[&4]);
                names
            };
        let names = run(setup());
        assert_eq!(names[&3], "bit_offset");
        assert_eq!(names[&4], "code_bits");
        let mut reset = setup();
        reset.0[0].value = Const(0);
        assert_eq!(run(reset)[&4], "code_bits");
        for i in 0..7 {
            let (mut code, mut locals, mut map) = setup();
            match i {
                0 => code[3].value = Const(1),
                1 => locals[0].width = Width::U64,
                2 => {
                    map.insert(7, "bit_offset".into());
                }
                3 => code.insert(
                    6,
                    Assignment {
                        destination: Reg(6).into(),
                        value: Const(0),
                    },
                ),
                4 => code[0].value = Const(3),
                5 => code[6].value = Expr::binary(Or, Register(Reg(4)), Register(Reg(6))),
                _ => {
                    map.insert(7, "code_bits".into());
                }
            }
            let names = run((code, locals, map));
            assert_eq!(
                names[&3],
                if i < 3 { "value0" } else { "bit_offset" },
                "case {i}"
            );
            assert_eq!(names[&4], "value1", "case {i}");
        }
    }
}
