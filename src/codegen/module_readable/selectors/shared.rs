//! An isolated table entry can start in raw registers, then fall through
//! to a block with named locals. Both ways into the entry must establish
//! the same bindings: dispatch sets them here, PC reentry in nv_resume.
use super::*;
use crate::control_flow::cfg::BlockId;
use crate::dataflow::module_local_plan::Binding;
use crate::model::ir::{IrInstruction, Place};
use std::cmp::Reverse;

#[derive(Default)]
pub(in crate::codegen::module_readable) struct Shared {
    branch: Option<u64>,
    loads: BTreeMap<usize, usize>,
    supplied: BTreeSet<(u64, usize, usize)>,
    emitted: bool,
}

impl Shared {
    pub(in crate::codegen::module_readable) fn recover(
        renderer: &Renderer<'_>,
        function: &FunctionPlan,
        local: Option<&Locals>,
        defaults: &BTreeMap<usize, usize>,
        falls_through: impl Fn(BlockId, u64) -> bool,
    ) -> Self {
        let Some(local) = local.filter(|l| !defaults.is_empty() && !l.register_steps.is_empty())
        else {
            return Self::default();
        };
        let mut branches = renderer
            .tails
            .transfers
            .iter()
            .filter(|(_, t)| t.function == function.function.address);
        let Some((&branch, transfer)) = branches.next() else {
            return Self::default();
        };
        if branches.next().is_some()
            || local
                .steps
                .get(&branch)
                .is_some_and(|step| !step.after.is_empty())
        {
            return Self::default();
        }
        // A second guard or a direct predecessor could bypass the shared
        // loads. No instruction may use a named local before the boundary.
        let cfg = function.shape.cfg();
        let mut users = BTreeMap::<usize, Vec<u64>>::new();
        let mut entries = 0;
        for &pc in transfer.cases.keys() {
            let Some(id) = cfg.block_at(pc) else { continue };
            let block = cfg.block(id);
            if id == cfg.entry()
                || !block.predecessors.is_empty()
                || block.instructions.len() != 1
                || !local.register_steps.contains(&pc)
                || !falls_through(id, block.end)
            {
                continue;
            }
            let (Some(Instruction::Core(insn)), Some(next)) =
                (renderer.instructions.get(&pc), local.steps.get(&block.end))
            else {
                continue;
            };
            if insn.control != Control::Next {
                continue;
            }
            entries += 1;
            for binding in &next.resume {
                if stable(insn, binding, defaults) {
                    users.entry(binding.local).or_default().push(pc);
                }
            }
        }
        let mut ranked: Vec<_> = users
            .into_iter()
            .filter(|(_, pcs)| pcs.len() >= 3 && 2 * pcs.len() > entries)
            .collect();
        ranked.sort_by_key(|(id, pcs)| (Reverse(pcs.len()), *id));
        let mut shared = Self::default();
        for (id, pcs) in ranked.into_iter().take(32) {
            let raw = defaults[&id];
            shared.branch = Some(branch);
            shared.loads.insert(id, raw);
            shared
                .supplied
                .extend(pcs.into_iter().map(|pc| (pc, id, raw)));
        }
        shared
    }

    pub(super) fn emit(&mut self, address: u64, local: &Locals, indent: usize, code: &mut String) {
        if self.branch != Some(address) {
            return;
        }
        for (&id, &raw) in &self.loads {
            line(code, indent, &format!("{} = r[{raw}];", local.names[id]));
        }
        self.emitted = true;
    }

    pub(in crate::codegen::module_readable) fn supplies(&self, pc: u64, binding: &Binding) -> bool {
        self.supplied
            .contains(&(pc, binding.local, binding.register.0))
    }

    pub(in crate::codegen::module_readable) fn check(&self) -> Result<(), String> {
        if self.branch.is_some() && !self.emitted {
            return Err("missing shared table-entry reloads".into());
        }
        Ok(())
    }
}

fn stable(insn: &IrInstruction, binding: &Binding, defaults: &BTreeMap<usize, usize>) -> bool {
    defaults.get(&binding.local) == Some(&binding.register.0)
        && !insn
            .assignments
            .iter()
            .any(|a| a.destination == Place::Register(binding.register))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::{Assignment, Reg};

    #[test]
    fn require_the_same_resume_source_and_no_overlapping_register_write() {
        let defaults = BTreeMap::from([(3, 5)]);
        let binding = Binding {
            local: 3,
            register: Reg(5),
        };
        let mut insn = IrInstruction {
            address: 9,
            size: 1,
            control: Control::Next,
            assignments: vec![],
        };
        assert!(stable(&insn, &binding, &defaults));
        assert!(!stable(
            &insn,
            &Binding {
                register: Reg(6),
                ..binding
            },
            &defaults
        ));
        assert!(!stable(
            &insn,
            &Binding {
                local: 4,
                ..binding
            },
            &defaults
        ));
        for index in [4, 5, 6] {
            insn.assignments.push(Assignment {
                destination: Reg(index).into(),
                value: Expr::Const(0),
            });
            assert_eq!(stable(&insn, &binding, &defaults), index == 4);
        }
    }
}
