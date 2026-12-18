//! Evidence for register names in x86 module regions. Labels suggest a local
//! partition. The allocation verifier decides whether it is legal to share.
use super::*;
mod frame;

#[derive(Default)]
pub(super) struct Names {
    pub(super) roles: BTreeMap<usize, &'static str>,
    pub labels: super::gotos::Labels,
}

impl Names {
    pub fn get(&self, reg: Reg) -> Option<&'static str> {
        self.roles.get(&reg.0).copied()
    }

    pub fn common(&self, regs: &[Reg]) -> Option<&'static str> {
        let first = self.get(*regs.first()?)?;
        regs.iter()
            .all(|&r| self.get(r) == Some(first))
            .then_some(first)
    }

    // The existing source-local allocator proposes a partition and checks
    // read correspondence for the complete map, including unknown values.
    pub fn lineages(&self, eligible: &[Reg]) -> Vec<(Reg, usize)> {
        let mut ids = BTreeMap::new();
        eligible
            .iter()
            .filter_map(|&reg| {
                let label = self.get(reg)?;
                let next = ids.len();
                Some((reg, *ids.entry(label).or_insert(next)))
            })
            .collect()
    }
}

pub(super) fn recover(
    program: &Program,
    parameters: &[Reg],
    initial: Option<&InitialTable>,
) -> Names {
    let mut names = super::refill::recover(program, parameters, initial).unwrap_or_default();
    let _ = frame::annotate(program, parameters, &mut names);
    names
}
