//! A recycled storage slot is not a reliable name for a source value. Split
//! the slot by proven role, then run the ordinary interference and phi checks
//! on the new plan before committing any names.
use super::{Definition, PointRole, Program, Site, SsaFunction};
use crate::dataflow::{ssa_destroy, ssa_locals::Plan};
use std::collections::BTreeMap;

/// Only renderer-provided, fixed identifiers, keyed by the defining write.
pub(crate) type LocalNames = BTreeMap<(u64, usize), &'static str>;
type Labels = BTreeMap<usize, &'static str>;

pub(super) fn lower(
    source: &Program,
    graph: &SsaFunction,
    roles: &BTreeMap<Site, PointRole>,
    plan: &Plan,
    names: &LocalNames,
) -> Option<(ssa_destroy::Recovery, Labels)> {
    if names.is_empty() {
        return None;
    }
    // Keep all unrelated values in their original groups. Removing the
    // named definitions may leave holes, so compact those groups first.
    let mut remaining = vec![usize::MAX; plan.local_count];
    let mut named = Vec::new();
    for (id, definition) in graph.values.iter().enumerate() {
        let slot = plan.by_value[id];
        if let Definition::Assignment { site, register } = definition
            && let Some(&name) = names.get(&(site.instruction, register.0))
            && matches!(roles.get(site), Some(PointRole::Assignment { .. }))
        {
            named.push((id, slot, name));
        } else {
            remaining[slot] = 0;
        }
    }
    if named.is_empty() {
        return None;
    }
    let mut first = 0;
    for slot in &mut remaining {
        if *slot != usize::MAX {
            *slot = first;
            first += 1;
        }
    }

    // Prefer a single variable per role across loops. If values interfere,
    // retain their old separation. Both choices must pass the usual checker.
    for separate in [false, true] {
        let mut slots = BTreeMap::new();
        let mut labels = Labels::new();
        let mut by_value: Vec<_> = plan.by_value.iter().map(|&slot| remaining[slot]).collect();
        for &(id, old, name) in &named {
            let key = (name, separate.then_some(old));
            let slot = *slots.entry(key).or_insert(first + labels.len());
            // Bound the number of new slots. A repeated role across
            // disjoint loops can cover many definitions with one slot.
            labels.insert(slot, name);
            if labels.len() > 256 {
                return None;
            }
            by_value[id] = slot;
        }
        let candidate = Plan {
            by_value,
            local_count: first + labels.len(),
        };
        if let Ok(lowered) = ssa_destroy::lower_with_plan(source, graph, candidate) {
            return Some((lowered.into_recovery(), labels));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::{Assignment, BinaryOp, Control, Expr, IrInstruction, Reg};

    #[test]
    fn a_role_cannot_merge_simultaneously_live_definitions_or_label_unrelated_values() {
        for both in [false, true] {
            let result = if both {
                Expr::binary(
                    BinaryOp::Add,
                    Expr::Register(Reg(0)),
                    Expr::Register(Reg(1)),
                )
            } else {
                Expr::Register(Reg(1))
            };
            let program = Program::new(
                10,
                3,
                vec![IrInstruction {
                    address: 10,
                    size: 1,
                    assignments: (0..3)
                        .map(|i| Assignment {
                            destination: Reg(i).into(),
                            value: Expr::Const(i as u64),
                        })
                        .collect(),
                    control: Control::Return(result),
                }],
            )
            .unwrap();
            let graph = SsaFunction::build(&program).unwrap();
            let roles = (0..3)
                .map(|i| {
                    (
                        Site {
                            instruction: 10,
                            assignment: Some(i),
                        },
                        PointRole::Assignment { original: i },
                    )
                })
                .collect();
            let plan = Plan {
                by_value: (0..graph.values.len()).collect(),
                local_count: graph.values.len(),
            };
            let names = BTreeMap::from([((10, 0), "input_byte"), ((10, 1), "input_byte")]);
            let (recovery, labels) = lower(&program, &graph, &roles, &plan, &names).unwrap();
            assert_eq!(labels.len(), if both { 2 } else { 1 });
            for (id, definition) in graph.values.iter().enumerate() {
                let named = matches!(
                    definition,
                    Definition::Assignment {
                        register: Reg(0 | 1),
                        ..
                    }
                );
                assert_eq!(labels.contains_key(&recovery.plan.by_value[id]), named);
            }
        }
    }
}
