//! Names inferred from stored purposes after candidate selection has finished.
//! Roles are annotations; allocation, widths and the selection score stay fixed.
use super::*;
use crate::dataflow::stored_roles::StoredRoles;

mod c_identifiers;

pub(super) fn annotate(
    source: &Program,
    locals: &mut [LocalValue],
    nodes: &[Node],
    stack_roles: Option<&crate::dataflow::stack_role::StackRoles>,
    options: ReadableOptions,
) {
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

fn anonymous(name: &str) -> bool {
    name == "value"
        || name
            .strip_prefix("value")
            .is_some_and(|suffix| !suffix.is_empty() && suffix.bytes().all(|c| c.is_ascii_digit()))
}

pub(super) fn finish(mut output: ReadableC) -> ReadableC {
    let proposed: Vec<_> = output
        .locals
        .iter()
        .enumerate()
        .filter_map(|(index, local)| {
            if !anonymous(&local.name) {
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
        for (index, _, _) in proposed {
            output.locals[index].role = None;
        }
        return output;
    };
    for (index, old, _) in proposed {
        if let Some(name) = names.get(&old) {
            output.locals[index].name = name.clone();
        } else {
            output.locals[index].role = None;
        }
    }
    if code != output.code {
        output.selection_cost = Some(cost);
        output.code = code;
    }
    output
}
