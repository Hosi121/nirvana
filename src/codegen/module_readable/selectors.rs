//! Dispatch a checked key directly when its actual PC agrees. The actual
//! target is read once and installed in s->pc before any of these decisions.
//! A stale or missing key can therefore reuse the same entry as a resumed PC.
use super::*;
use crate::codegen::{module_switch_keys::KeyUse, module_tail_dispatch::Transfer};
use std::collections::BTreeSet;

mod shared;
pub(super) use shared::Shared;

pub(super) struct Dispatch {
    pub cases: Vec<Case>,
    pub shared: Shared,
}

// The original guard and its final break. A failed match must still
// leave this key switch and test the actual PC on the residual path.
pub(super) struct Case {
    pub target: u64,
    pub indent: usize,
    pub range: std::ops::Range<usize>,
}

#[derive(Debug, PartialEq)]
struct Group {
    keys: Vec<u64>,
    targets: Vec<(u64, usize)>,
}

// Two indices may share the C case body only when their complete sets
// of (actual PC, reentry label) agree. Preserve order by the first key.
fn groups(use_: &KeyUse) -> Vec<Group> {
    let mut by_key = BTreeMap::<_, Vec<_>>::new();
    for (&(key, target), &label) in &use_.cases {
        by_key.entry(key).or_default().push((target, label));
    }
    let mut aliases = BTreeMap::<_, Vec<_>>::new();
    for (key, targets) in by_key {
        aliases.entry(targets).or_default().push(key);
    }
    let mut result: Vec<_> = aliases
        .into_iter()
        .map(|(targets, keys)| Group { keys, targets })
        .collect();
    result.sort_by_key(|g| g.keys[0]);
    result
}

impl Renderer<'_> {
    pub(super) fn selector_cases(
        &self,
        address: u64,
        guarded: Option<&Transfer>,
        local: Option<&Locals>,
        indent: usize,
        code: &mut String,
        mut dispatch: Option<&mut Dispatch>,
    ) -> Result<BTreeSet<u64>, String> {
        let function = self
            .plan
            .functions
            .iter()
            .find(|f| f.resumes.contains_key(&address))
            .ok_or("selector transfer owner missing")?;
        if guarded.is_some()
            && let (Some(state), Some(local)) = (dispatch.as_deref_mut(), local)
        {
            state.shared.emit(address, local, indent, code);
        }
        let uses = guarded.and_then(|_| self.keys.branches.get(&address));
        for (id, _) in self
            .keys
            .snapshots
            .iter()
            .enumerate()
            .filter(|(_, s)| s.function == function.function.address)
        {
            if uses.is_some_and(|uses| uses.iter().any(|u| u.snapshot == id)) {
                line(
                    code,
                    indent,
                    &format!("unsigned nv_had_key_{id}=nv_key_valid_{id};"),
                );
            }
            line(code, indent, &format!("nv_key_valid_{id}=0;"));
        }
        let mut keyed = BTreeSet::new();
        for use_ in uses.into_iter().flatten() {
            let id = use_.snapshot;
            line(code, indent, &format!("if (nv_had_key_{id}) {{"));
            line(code, indent + 1, &format!("switch (nv_key_{id}) {{"));
            for Group { keys, targets } in groups(use_) {
                for value in keys {
                    line(code, indent + 2, &format!("case UINT64_C({value}):"));
                }
                let start = code.len();
                let direct = match targets.as_slice() {
                    [(target, _)] if !needs_reload(local, *target) => Some(*target),
                    _ => None,
                };
                for (target, label) in targets {
                    if function.resumes.get(&target) != Some(&label) {
                        return Err("selector target does not match function entry map".into());
                    }
                    keyed.insert(target);
                    line(
                        code,
                        indent + 3,
                        &format!(
                            "if (nv_target == UINT64_C({target:#x})) {}",
                            guarded_jump(self.notes, local, target, label)
                        ),
                    );
                }
                line(code, indent + 3, "break;");
                if let (Some(target), Some(state)) = (direct, dispatch.as_deref_mut())
                    && state.cases.len() < 256
                {
                    state.cases.push(Case {
                        target,
                        indent: indent + 3,
                        range: start..code.len(),
                    });
                }
            }
            line(code, indent + 2, "default: break;");
            line(code, indent + 1, "}");
            line(code, indent, "}");
        }
        Ok(keyed)
    }

    pub(super) fn target_cases(
        &self,
        guarded: &Transfer,
        keyed: &BTreeSet<u64>,
        local: Option<&Locals>,
        indent: usize,
        code: &mut String,
    ) {
        line(code, indent, "switch (nv_target) {");
        let mut resume = Vec::new();
        for (&target, &label) in &guarded.cases {
            // Matching (key, PC) pairs have already left the switch above.
            // On the residual path share one checked reload for their PCs.
            // A target without a key retains its direct fast path.
            if needs_reload(local, target) || (keyed.len() > 1 && keyed.contains(&target)) {
                resume.push(target);
            } else {
                line(
                    code,
                    indent + 1,
                    &format!(
                        "case UINT64_C({target:#x}): {}",
                        guarded_jump(self.notes, local, target, label)
                    ),
                );
            }
        }
        if !resume.is_empty() {
            for target in resume {
                line(code, indent + 1, &format!("case UINT64_C({target:#x}):"));
            }
            line(code, indent + 2, "goto nv_resume;");
        }
        line(code, indent + 1, "default:");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn aliases_require_the_entire_target_and_label_set() {
        let keys = KeyUse {
            snapshot: 0,
            cases: BTreeMap::from([
                ((1, 23), 4),
                ((9, 23), 4),
                ((2, 23), 4),
                ((2, 54), 1),
                ((0, 42), 7),
                ((5, 23), 9),
            ]),
        };
        assert_eq!(
            groups(&keys),
            [
                Group {
                    keys: vec![0],
                    targets: vec![(42, 7)]
                },
                Group {
                    keys: vec![1, 9],
                    targets: vec![(23, 4)]
                },
                Group {
                    keys: vec![2],
                    targets: vec![(23, 4), (54, 1)]
                },
                Group {
                    keys: vec![5],
                    targets: vec![(23, 9)]
                },
            ]
        );
    }
}
