use std::cmp::Reverse;
use std::collections::BTreeMap;

use super::{Locals, REGISTER_COUNT};

/// Seed commonly repeated reloads before the PC switch. Each case overrides
/// exceptions, and locals outside its live set are never consumed there.
pub(super) fn resume_defaults(local: &Locals) -> BTreeMap<usize, usize> {
    const INLINE_BINDINGS: usize = 16_384;
    const MAX_DEFAULTS: usize = 2 * REGISTER_COUNT;

    if local.steps.values().map(|s| s.resume.len()).sum::<usize>() <= INLINE_BINDINGS {
        return BTreeMap::new();
    }

    // The plan gives resume locals dense IDs. Store only observed registers
    // per local, so a new source shifts at most REGISTER_COUNT entries.
    let mut counts = vec![Vec::<(usize, usize)>::new(); local.local_count];
    for binding in local.steps.values().flat_map(|step| &step.resume) {
        let sources = &mut counts[binding.local];
        let raw = binding.register.0;
        match sources.binary_search_by_key(&raw, |&(register, _)| register) {
            Ok(i) => sources[i].1 += 1,
            Err(i) => sources.insert(i, (raw, 1)),
        }
    }

    // Only the winning register of each local can make the cut. Include
    // the local ID in the rank to break ties at the cutoff deterministically.
    let mut candidates = Vec::new();
    for (index, sources) in counts.into_iter().enumerate() {
        if let Some((register, count)) = sources
            .into_iter()
            .filter(|&(_, count)| count > 1)
            .min_by_key(|&(register, count)| (Reverse(count), register))
        {
            candidates.push((Reverse(count), index, register));
        }
    }
    if candidates.len() > MAX_DEFAULTS {
        candidates.select_nth_unstable(MAX_DEFAULTS);
        candidates.truncate(MAX_DEFAULTS);
    }
    candidates
        .into_iter()
        .map(|(_, index, register)| (index, register))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dataflow::module_local_plan::{Binding, StepLocals};
    use crate::model::ir::Reg;

    fn locals(count: usize, rows: impl IntoIterator<Item = Vec<(usize, usize)>>) -> Locals {
        let steps = rows
            .into_iter()
            .enumerate()
            .map(|(pc, row)| {
                let resume = row
                    .into_iter()
                    .map(|(local, raw)| Binding {
                        local,
                        register: Reg(raw),
                    })
                    .collect();
                (
                    pc as u64,
                    StepLocals {
                        resume,
                        assignments: vec![],
                        after: vec![],
                    },
                )
            })
            .collect();
        Locals {
            local_count: count,
            names: vec![],
            used_locals: (0..count).collect(),
            steps,
            register_steps: Default::default(),
            canonical_resume_bindings: 0,
        }
    }

    #[test]
    fn explicit_through_16384_bindings_and_singletons_stay_explicit() {
        let mut plan = locals(65, (0..256).map(|_| (0..64).map(|i| (i, i)).collect()));
        assert!(resume_defaults(&plan).is_empty());
        plan.steps.get_mut(&0).unwrap().resume.push(Binding {
            local: 64,
            register: Reg(64),
        });
        let expected = (0..64).map(|i| (i, i)).collect::<BTreeMap<_, _>>();
        assert_eq!(resume_defaults(&plan), expected);
    }

    #[test]
    fn lower_register_wins_ties_and_case_overrides_restore_every_read() {
        let plan = locals(
            66,
            (0..258).map(|pc| {
                let mut row: Vec<_> = (0..64).map(|i| (i, i)).collect();
                row.push((64, if pc < 129 { 67 } else { 65 }));
                row.push((65, if pc < 128 { 66 } else { 68 }));
                row
            }),
        );
        let defaults = resume_defaults(&plan);
        assert_eq!(defaults[&64], 65);
        assert_eq!(defaults[&65], 68);
        for step in plan.steps.values() {
            let mut restored = defaults.clone();
            for binding in &step.resume {
                if defaults.get(&binding.local) != Some(&binding.register.0) {
                    restored.insert(binding.local, binding.register.0);
                }
            }
            for binding in &step.resume {
                assert_eq!(restored[&binding.local], binding.register.0);
            }
        }
    }

    #[test]
    fn top_160_prefer_frequency_then_lower_local() {
        let plan = locals(
            162,
            (0..300).map(|pc| {
                let start = (pc % 3) * 54;
                let mut row: Vec<_> = (0..54).map(|i| (start + i, i)).collect();
                if pc % 3 != 2 {
                    row.push((161, 54));
                }
                row
            }),
        );
        let defaults = resume_defaults(&plan);
        assert_eq!(defaults.len(), 160);
        assert_eq!(defaults[&161], 54);
        assert!(defaults.keys().copied().eq((0..159).chain([161])));
    }
}
