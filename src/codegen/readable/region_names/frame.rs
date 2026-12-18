//! Give an entry's guest frame a stable name before local allocation.
//! The x86 module parameter is the initial RSP. All accesses keep their
//! original integer addresses, order and checks, even under aliasing.
use super::*;
use BinaryOp::{Add, Sub};
use Expr::{Binary, Const, Register};

#[derive(Default)]
struct Uses {
    reads: BTreeSet<u64>,
    writes: BTreeSet<u64>,
}

impl Uses {
    fn observe(&mut self, base: Reg, size: u64, address: &Expr, width: Width, store: bool) {
        let offset = match address {
            Register(r) if *r == base => 0,
            Binary(Add, x, y) => match (&**x, &**y) {
                (Register(r), Const(k)) | (Const(k), Register(r)) if *r == base => *k,
                _ => return,
            },
            _ => return,
        };
        if offset
            .checked_add(width.bytes() as u64)
            .is_some_and(|end| end <= size)
        {
            if store {
                self.writes.insert(offset);
            } else {
                self.reads.insert(offset);
            }
        }
    }
}

pub(super) fn annotate(program: &Program, params: &[Reg], names: &mut Names) -> Option<()> {
    let rsp = Reg(crate::x86::RSP);
    if !params.contains(&rsp) || names.get(rsp).is_some() || program.register_count() > 4096 {
        return None;
    }
    let entry = program.cfg().block(program.cfg().entry());
    let mut candidates = program.instructions()[entry.instructions.clone()]
        .iter()
        .flat_map(|i| &i.assignments)
        .filter_map(|a| {
            let Place::Register(r) = a.destination else {
                return None;
            };
            let Binary(Sub, x, y) = &a.value else {
                return None;
            };
            let Const(size @ 8..=0x1000000) = **y else {
                return None;
            };
            (**x == Register(rsp) && !params.contains(&r)).then_some((r, size))
        });
    let (frame, size) = candidates.next()?;
    if candidates.next().is_some() || names.get(frame).is_some() {
        return None;
    }
    let mut seen = false;
    let mut uses = Uses::default();
    for (i, a) in program
        .instructions()
        .iter()
        .flat_map(|i| &i.assignments)
        .enumerate()
    {
        if i >= 65_536 {
            return None;
        }
        match &a.destination {
            Place::Register(r) if *r == rsp => return None,
            Place::Register(r) if *r == frame => {
                if seen {
                    return None;
                }
                seen = true;
            }
            Place::Memory { address, width } => uses.observe(frame, size, address, *width, true),
            _ => {}
        }
        if let Expr::Load { address, width } = &a.value {
            uses.observe(frame, size, address, *width, false)
        }
    }
    if uses.reads.is_empty()
        || uses.writes.is_empty()
        || uses.reads.union(&uses.writes).take(3).count() < 3
    {
        return None;
    }
    names.roles.insert(rsp.0, "stack_pointer");
    names.roles.insert(frame.0, "frame_base");
    Some(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::IrInstruction;
    use Width::U32;
    fn set(id: usize, value: Expr) -> Assignment {
        Assignment {
            destination: Reg(id).into(),
            value,
        }
    }
    fn fixture() -> Vec<Assignment> {
        let address = |n| Expr::binary(Add, Register(Reg(6)), Const(n));
        vec![
            set(6, Expr::binary(Sub, Register(Reg(4)), Const(64))),
            Assignment {
                destination: Place::Memory {
                    address: address(24),
                    width: U32,
                },
                value: Const(17),
            },
            set(7, Expr::load(address(16), U32)),
            set(
                1,
                Expr::load(Expr::binary(Add, Const(60), Register(Reg(6))), U32),
            ),
        ]
    }

    #[test]
    fn module_frame_has_one_definition_from_unmodified_rsp_and_distinct_in_frame_accesses() {
        let scan = |assignments| {
            let program = Program::new(
                0,
                8,
                vec![IrInstruction {
                    address: 0,
                    size: 1,
                    assignments,
                    control: Control::Return(Register(Reg(1))),
                }],
            )
            .unwrap();
            let mut names = Names::default();
            annotate(&program, &[Reg(4), Reg(5)], &mut names)?;
            Some(names)
        };
        let names = scan(fixture()).unwrap();
        assert_eq!(names.get(Reg(4)), Some("stack_pointer"));
        assert_eq!(names.get(Reg(6)), Some("frame_base"));
        assert_eq!(names.get(Reg(1)), None);
        for i in 0..7 {
            let mut v = fixture();
            match i {
                0 => v.push(set(4, Const(64))),
                1 => v.push(set(6, Const(0))),
                2 => v.push(set(1, v[0].value.clone())),
                3 => v[0].value = Expr::binary(Sub, Register(Reg(5)), Const(64)),
                4 => v[0].value = Expr::binary(Sub, Register(Reg(4)), Const(63)),
                5 => {
                    v[3].value =
                        Expr::load(Expr::binary(Add, Register(Reg(6)), Const(u64::MAX)), U32)
                }
                _ => {
                    v[1] = set(
                        3,
                        Expr::load(Expr::binary(Add, Register(Reg(6)), Const(24)), U32),
                    )
                }
            }
            assert!(scan(v).is_none(), "mutation {i}");
        }
    }
}
