//! A return-code slot must have known word-sized assignments and no
//! reader other than a real RET. A computed exit PC is not a return.
use super::*;
use crate::control_flow::cfg::BlockId;

const NAME: &str = "return_code";

pub(super) fn negative_word(name: &str, width: Width, value: &Expr) -> Option<i32> {
    let Expr::Const(n) = *value else { return None };
    let code = u32::try_from(n).ok()? as i32;
    (name == NAME && width == Width::U32 && (-4096..0).contains(&code)).then_some(code)
}

fn mentions(expr: &Expr, reg: Reg, work: &mut usize) -> Option<bool> {
    let mut stack = vec![expr];
    while let Some(x) = stack.pop() {
        *work = work.checked_sub(1)?;
        if matches!(x, Expr::Register(r) if *r == reg) {
            return Some(true);
        }
        stack.extend(x.children().into_iter().flatten());
    }
    Some(false)
}

fn returned(program: &Program, returns: &BTreeSet<u64>) -> Option<Reg> {
    let mut found = None;
    let mut matched = 0;
    for i in program.instructions() {
        if returns.contains(&i.address) {
            matched += 1;
            let Control::Return(Expr::Register(r)) = i.control else {
                return None;
            };
            if found.replace(r).is_some_and(|prev| prev != r) {
                return None;
            }
        }
    }
    (matched == returns.len()).then_some(found)?
}

fn assignments(
    program: &Program,
    returns: &BTreeSet<u64>,
    reg: Reg,
) -> Option<BTreeMap<i32, Vec<BlockId>>> {
    let mut work = 1_000_000usize;
    let mut assigned = BTreeSet::new();
    let mut labels = BTreeMap::<i32, Vec<BlockId>>::new();
    for block in program.cfg().blocks() {
        let steps = &program.instructions()[block.instructions.clone()];
        let single = block.predecessors.len() >= 2
            && steps.iter().flat_map(|i| &i.assignments).take(2).count() == 1;
        for i in steps {
            match &i.control {
                Control::Return(_) if returns.contains(&i.address) => {}
                Control::Return(value)
                | Control::Branch {
                    condition: value, ..
                } if mentions(value, reg, &mut work)? => return None,
                _ => {}
            }
            for a in &i.assignments {
                if matches!(a.destination, Place::Register(id) if id == reg) {
                    let Expr::Const(n) = a.value else { return None };
                    let code = u32::try_from(n).ok()? as i32;
                    assigned.insert(code);
                    if single && (-4096..=4096).contains(&code) {
                        labels.entry(code).or_default().push(block.id);
                    }
                } else if matches!(&a.destination, Place::Memory { address, .. } if mentions(address, reg, &mut work)?)
                    || mentions(&a.value, reg, &mut work)?
                {
                    return None;
                }
            }
        }
    }
    (assigned.len() >= 2).then_some(labels)
}

pub(super) fn annotate(
    program: &Program,
    returns: &BTreeSet<u64>,
    locals: &mut [LocalValue],
    names: &mut BTreeMap<usize, String>,
    labels: &mut gotos::Labels,
) -> Option<()> {
    let reg = returned(program, returns)?;
    let local = locals.iter_mut().find(|l| l.registers == [reg])?;
    if local.width != Width::U32
        || local.signed_width.is_some()
        || local.role.is_some()
        || names.values().any(|name| name == NAME)
        || !late_names::anonymous(&local.name)
    {
        return None;
    }
    if names.get(&reg.0)? != &local.name
        || names.values().filter(|name| **name == local.name).count() != 1
    {
        return None;
    }
    let codes = assignments(program, returns, reg)?;
    local.name = NAME.into();
    names.insert(reg.0, NAME.into());
    for (value, locations) in codes {
        if let [id] = locations[..] {
            let suffix = if value < 0 {
                format!("neg{}", -value)
            } else {
                value.to_string()
            };
            labels.insert(id, format!("set_result_{suffix}"));
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::IrInstruction;
    use Expr::{Const, Register};

    fn fixture() -> Vec<IrInstruction> {
        let step = |address, assignments, control| IrInstruction {
            address,
            size: 1,
            assignments,
            control,
        };
        let code = |n| {
            vec![Assignment {
                destination: Reg(1).into(),
                value: Const(n),
            }]
        };
        let cond = |target| Control::Branch {
            condition: Register(Reg(0)),
            target,
        };
        vec![
            step(0, vec![], cond(3)),
            step(1, vec![], cond(3)),
            step(2, code(0), Control::Jump(4)),
            step(3, code(0xffff_fffb), Control::Jump(4)),
            step(4, vec![], Control::Return(Register(Reg(1)))),
        ]
    }
    fn local() -> LocalValue {
        LocalValue {
            register: Reg(1),
            registers: vec![Reg(1)],
            width: Width::U32,
            name: "value7".into(),
            signed_width: None,
            address_width: None,
            role: None,
        }
    }
    fn check(code: Vec<IrInstruction>, returns: &[u64], local: LocalValue) -> Option<String> {
        let program = Program::new(0, 3, code).unwrap();
        let mut names = BTreeMap::from([(1, local.name.clone())]);
        let mut locals = [local];
        let mut labels = gotos::Labels::default();
        let returns = returns.iter().copied().collect();
        let result = annotate(&program, &returns, &mut locals, &mut names, &mut labels);
        if result.is_none() {
            assert_eq!(names[&1], "value7");
            assert_eq!(locals[0].name, "value7");
        }
        result?;
        assert_eq!(names[&1], NAME);
        assert_eq!(locals[0].name, NAME);
        Some(labels.name(program.cfg().block_at(3)?))
    }

    #[test]
    fn only_annotate_a_dedicated_returned_word() {
        assert_eq!(
            check(fixture(), &[4], local()).as_deref(),
            Some("set_result_neg5")
        );
        for set in [&[][..], &[0], &[4, 8]] {
            assert!(check(fixture(), set, local()).is_none());
        }
        for l in [
            LocalValue {
                width: Width::U64,
                ..local()
            },
            LocalValue {
                registers: vec![Reg(1), Reg(2)],
                ..local()
            },
        ] {
            assert!(check(fixture(), &[4], l).is_none());
        }
        for i in 0..7 {
            let mut v = fixture();
            match i {
                0 => v[2].assignments[0].value = Register(Reg(0)),
                1 => v[2].assignments[0].value = Const(u64::MAX),
                2 => v[2].assignments[0].value = Const(0xffff_fffb),
                3 => v[3].control = Control::Return(Register(Reg(1))),
                4 => {
                    v[1].control = Control::Branch {
                        condition: Register(Reg(1)),
                        target: 3,
                    }
                }
                5 => v[4].assignments.push(Assignment {
                    destination: Place::Memory {
                        address: Register(Reg(1)),
                        width: Width::U8,
                    },
                    value: Const(0),
                }),
                _ => v[4].assignments.push(Assignment {
                    destination: Reg(2).into(),
                    value: Expr::load(Register(Reg(1)), Width::U32),
                }),
            }
            assert!(check(v, &[4], local()).is_none(), "mutation {i}");
        }
    }
    #[test]
    fn spell_only_small_negative_words_by_unsigned_conversion() {
        let n = Const(0xffff_fffc);
        assert_eq!(negative_word(NAME, Width::U32, &n), Some(-4));
        for (id, width, value) in [
            ("value7", Width::U32, n.clone()),
            (NAME, Width::U64, n),
            (NAME, Width::U32, Const(0)),
            (NAME, Width::U32, Const(u64::MAX)),
            (NAME, Width::U32, Const(0xffff_efff)),
        ] {
            assert_eq!(negative_word(id, width, &value), None);
        }
    }
}
