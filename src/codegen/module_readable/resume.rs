use std::cmp::Reverse;
use std::collections::BTreeMap;

use super::{Locals, REGISTER_COUNT};

/// Seed commonly repeated reloads before the PC switch. Each case overrides
/// exceptions, and locals outside its live set are never consumed there.
pub(super) fn resume_defaults(local: &Locals) -> BTreeMap<usize, usize> {
    const SMALL_TABLE: usize = 256;
    const LARGE_TABLE: usize = 16_384;
    const MAX_DEFAULTS: usize = 2 * REGISTER_COUNT;

    let bindings = local.steps.values().map(|s| s.resume.len()).sum::<usize>();
    if bindings < SMALL_TABLE {
        return BTreeMap::new();
    }
    // An unconditional load costs a live value at the dispatch. In a
    // medium-sized table seed only common pairs. For very large tables
    // keep the existing size bound by sharing even infrequent repeats.
    let minimum = if bindings > LARGE_TABLE {
        2
    } else {
        (local.steps.len() + local.register_steps.len())
            .div_ceil(4)
            .max(4)
    };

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
            .filter(|&(_, count)| count >= minimum)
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
    fn keep_small_tables_explicit_and_include_all_pcs_in_the_frequency() {
        let mut plan = locals(6, (0..63).map(|_| (0..4).map(|i| (i, i)).collect()));
        assert!(resume_defaults(&plan).is_empty());
        // The first four pairs are frequent. The other two appear at
        // exactly a quarter and just under a quarter of 64 resume sites.
        for i in 0..16 {
            let row = &mut plan.steps.get_mut(&i).unwrap().resume;
            row.push(Binding {
                local: 4,
                register: Reg(6),
            });
            if i < 15 {
                row.push(Binding {
                    local: 5,
                    register: Reg(7),
                });
            }
        }
        plan.register_steps.insert(63);
        let defaults = resume_defaults(&plan);
        assert_eq!(defaults.len(), 5);
        assert_eq!(defaults[&4], 6);
        plan.register_steps.insert(64);
        assert_eq!(resume_defaults(&plan).len(), 4);
    }

    #[test]
    fn very_large_tables_share_rare_repeats_but_never_singletons() {
        let mut plan = locals(66, (0..256).map(|_| (0..64).map(|i| (i, i)).collect()));
        for i in 0..2 {
            plan.steps.get_mut(&i).unwrap().resume.push(Binding {
                local: 64,
                register: Reg(64),
            });
        }
        plan.steps.get_mut(&0).unwrap().resume.push(Binding {
            local: 65,
            register: Reg(65),
        });
        let expected = (0..65).map(|i| (i, i)).collect::<BTreeMap<_, _>>();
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
