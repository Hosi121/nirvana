//! Validate displayed slot numbers independently of the run-time
//! dispatch. The actual PC is still the switch selector.
use super::*;

#[derive(Debug)]
pub(in crate::codegen) struct InitialTable {
    pub branch: u64,
    pub base: u64,
    pub targets: Vec<u64>,
}

impl InitialTable {
    pub(super) fn read(module: &Module, guards: &BTreeMap<u64, Vec<u64>>) -> Option<Self> {
        let mut candidates = module
            .jump_tables
            .iter()
            .filter(|t| guards.contains_key(&t.branch));
        let table = candidates.next()?;
        if candidates.next().is_some()
            || table.width != crate::model::ir::Width::U32
            || !table.signed
            || table.bias != table.table
            || !(3..=256).contains(&table.entries.len())
        {
            return None;
        }
        let mut targets = Vec::new();
        for e in &table.entries {
            let addr = table.table.checked_add(targets.len() as u64 * 4)?;
            if addr != e.address || slot::initial_target(module, table, addr) != Some(e.target) {
                return None;
            }
            targets.push(e.target);
        }
        Some(Self {
            branch: table.branch,
            base: table.table,
            targets,
        })
    }
}
