//! Names inferred from stored purposes after candidate selection has finished.
//! Roles are annotations; allocation, widths and the selection score stay fixed.
use super::*;
use crate::dataflow::stored_roles::StoredRoles;

mod c_identifiers;
pub(super) mod transitions;

pub(super) fn annotate(
    source: &Program,
    locals: &mut [LocalValue],
    nodes: &[Node],
    stack_roles: Option<&crate::dataflow::stack_role::StackRoles>,
    options: ReadableOptions,
) {
    // Refine the role annotation after allocation. Names remain unchanged
    // until finish(), so candidate selection uses its original render score.
    if locals
        .iter()
        .any(|local| local.role == Some(ValueRole::Accumulator))
    {
        let groups: BTreeMap<_, _> = locals
            .iter()
            .enumerate()
            .flat_map(|(index, local)| local.registers.iter().map(move |reg| (reg.0, index)))
            .collect();
        if let Some(counters) =
            crate::dataflow::value_role::compound_counters(nodes, |reg| groups.get(&reg.0).copied())
        {
            for (index, local) in locals.iter_mut().enumerate() {
                if local.role == Some(ValueRole::Accumulator) && counters.contains(&index) {
                    local.role = Some(ValueRole::Counter);
                }
            }
        }
    }
    if !options.compact_memory || locals.iter().all(|local| local.role.is_some()) {
        return;
    }
    let Some(stack) = options.stack_register else {
        return;
    };
    let Some(purposes) = StoredRoles::analyze(source, stack) else {
        return;
    };
    if purposes.cells().is_empty() {
        return;
    }
    let groups: BTreeMap<_, _> = locals
        .iter()
        .enumerate()
        .flat_map(|(index, local)| local.registers.iter().map(move |reg| (reg.0, index)))
        .collect();
    let Some(blocked) =
        crate::dataflow::value_role::blocked_names(nodes, |reg| groups.get(&reg.0).copied())
    else {
        return;
    };
    for (index, local) in locals.iter_mut().enumerate() {
        if local.role.is_some()
            || blocked.contains(&index)
            || local.registers.iter().any(|&reg| {
                stack_roles
                    .and_then(|roles| roles.register_role(reg))
                    .is_some()
            })
        {
            continue;
        }
        local.role = purposes.group_role(&local.registers);
    }
}

pub(super) fn anonymous(name: &str) -> bool {
    numbered(name, "value")
}

fn numbered(name: &str, stem: &str) -> bool {
    name == stem
        || name
            .strip_prefix(stem)
            .is_some_and(|suffix| !suffix.is_empty() && suffix.bytes().all(|c| c.is_ascii_digit()))
}

fn clear_hint(local: &mut LocalValue, old: &str) {
    local.role = if numbered(old, "accumulator") {
        Some(ValueRole::Accumulator)
    } else {
        None
    };
}

pub(super) fn finish(mut output: ReadableC) -> ReadableC {
    let proposed: Vec<_> = output
        .locals
        .iter()
        .enumerate()
        .filter_map(|(index, local)| {
            if !anonymous(&local.name)
                && !(local.role == Some(ValueRole::Counter) && numbered(&local.name, "accumulator"))
            {
                return None;
            }
            Some((index, local.name.clone(), local.role?.stem()))
        })
        .collect();
    if proposed.is_empty() {
        return output;
    }
    let cost = super::pipeline::render_cost(&output);
    let names: Vec<_> = proposed
        .iter()
        .map(|(_, old, stem)| (old.clone(), *stem))
        .collect();
    let renamed = c_identifiers::rename(&output.code, &names);
    let Some((code, names)) = renamed else {
        for (index, old, _) in proposed {
            clear_hint(&mut output.locals[index], &old);
        }
        return output;
    };
    for (index, old, _) in proposed {
        if let Some(name) = names.get(&old) {
            output.locals[index].name = name.clone();
        } else {
            clear_hint(&mut output.locals[index], &old);
        }
    }
    if code != output.code {
        output.selection_cost = Some(cost);
        output.code = code;
    }
    output
}
