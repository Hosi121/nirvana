//! Recover a switch over the captured transfer PC in a checked goto layout.
//! A case can own a stretch of existing code only at cuts that no implicit
//! edge crosses. Explicit branches into shared tails retain their labels.
use super::*;

mod check;
mod follow;

type Routes = BTreeMap<BlockId, Vec<(BlockId, Transfer)>>;

struct Ladder {
    first: usize,
    default: usize,
    selector: Reg,
    keys: BTreeMap<BlockId, Vec<u64>>,
}

fn test(expr: &Expr) -> Option<(Reg, u64, usize)> {
    let Expr::Binary(op, x, y) = expr else {
        return None;
    };
    let equal = match op {
        BinaryOp::Eq => 0,
        BinaryOp::Ne => 1,
        _ => return None,
    };
    match (&**x, &**y) {
        (Expr::Register(r), Expr::Const(k)) | (Expr::Const(k), Expr::Register(r)) => {
            Some((*r, *k, equal))
        }
        _ => None,
    }
}

fn find(
    program: &Program,
    events: &[Event],
    routes: &Routes,
    protected: &BTreeSet<BlockId>,
) -> Option<Ladder> {
    let mut depth = 0;
    let mut work = events.len().checked_mul(4)?;
    for (start, &event) in events.iter().enumerate() {
        match event {
            Event::Open(_) => {
                depth += 1;
                continue;
            }
            Event::Close(_) => {
                depth -= 1;
                continue;
            }
            Event::Block(_) if depth != 0 => continue,
            _ => {}
        }
        let mut selector = None;
        let mut keys = BTreeMap::<BlockId, Vec<u64>>::new();
        let mut distinct = BTreeSet::new();
        for (i, &event) in events.iter().enumerate().skip(start) {
            work = work.checked_sub(1)?;
            let Event::Block(id) = event else { break };
            if protected.contains(&id) {
                break;
            }
            let block = program.cfg().block(id);
            let ins = &program.instructions()[block.instructions.clone()];
            if ins.iter().any(|a| !a.assignments.is_empty()) {
                break;
            }
            match &ins.last()?.control {
                Control::Branch { condition, .. } => {
                    let Some((reg, key, yes)) = test(condition) else {
                        break;
                    };
                    if *selector.get_or_insert(reg) != reg || !distinct.insert(key) {
                        break;
                    }
                    let edges = routes.get(&id)?;
                    let (target, kind) = edges[yes];
                    let (other, miss) = edges[1 - yes];
                    if kind != Transfer::Goto(target)
                        || miss != Transfer::Fallthrough
                        || events.get(i + 1) != Some(&Event::Block(other))
                    {
                        break;
                    }
                    keys.entry(target).or_default().push(key);
                }
                Control::Return(Expr::Register(reg))
                    if selector == Some(*reg) && distinct.len() >= 3 =>
                {
                    return Some(Ladder {
                        first: start,
                        default: i,
                        selector: *reg,
                        keys,
                    });
                }
                _ => break,
            }
        }
    }
    None
}

// Treat each top-level loop as an indivisible unit. Every transfer to a
// different unit except goto needs adjacency (including a loop's break).
// These constraints are derived from the already verified edge table.
fn cuts(events: &[Event], routes: &Routes) -> Option<BTreeSet<usize>> {
    let mut owner = BTreeMap::new();
    let mut cuts = BTreeSet::from([events.len()]);
    let mut depth = 0usize;
    let mut root = 0;
    for (i, &event) in events.iter().enumerate() {
        if depth == 0 {
            root = i;
            cuts.insert(root);
        }
        match event {
            Event::Open(_) => depth += 1,
            Event::Close(_) => depth = depth.checked_sub(1)?,
            Event::Block(id) => {
                owner.insert(id, root);
            }
        }
    }
    if depth != 0 {
        return None;
    }
    for (&id, edges) in routes {
        let a = owner.get(&id)?;
        for (other, kind) in edges {
            let b = owner.get(other)?;
            if a != b && !matches!(kind, Transfer::Goto(_)) {
                if !matches!(kind, Transfer::Fallthrough | Transfer::Break) || a > b {
                    return None;
                }
                cuts.remove(b);
            }
        }
    }
    Some(cuts)
}

pub(super) struct Choices {
    pub primary: Switch,
    pub alternative: Option<Switch>,
}

#[derive(Clone)]
pub(super) struct Switch {
    pub(super) dispatch: u64,
    pub events: Vec<Event>,
    pub omit_labels: BTreeSet<BlockId>,
    selector: Reg,
    first: usize,
    end: usize,
    cases: BTreeMap<usize, Vec<u64>>,
    pub(super) jumps: Vec<(u64, BlockId)>,
    pub(super) exits: BTreeMap<(BlockId, BlockId), Transfer>,
    // The enclosing break would reach this block if the loop were
    // completely replaced by a call. Filled by the final syntax check.
    pub(super) after_loops: BTreeMap<BlockId, BlockId>,
}

pub(super) fn recover(
    program: &Program,
    events: &[Event],
    entry: BlockId,
    targets: &impl Fn(BlockId) -> Vec<BlockId>,
    transfer: &impl Fn(BlockId, BlockId) -> Transfer,
) -> Option<Choices> {
    if events.len() > 4096 {
        return None;
    }
    let mut protected = BTreeSet::from([entry]);
    let mut routes = Routes::new();
    for &event in events {
        if let Event::Block(id) = event {
            let mut edges = Vec::new();
            for dst in targets(id) {
                let kind = transfer(id, dst);
                if matches!(kind, Transfer::Goto(_)) {
                    protected.insert(dst);
                }
                edges.push((dst, kind));
            }
            routes.insert(id, edges);
        }
    }
    let Ladder {
        first,
        default,
        selector,
        mut keys,
    } = find(program, events, &routes, &protected)?;
    let cuts = cuts(events, &routes)?;
    // A bare return is a hard cut. No change to code before the ladder.
    let mut after = default + 1;
    if !cuts.contains(&after) {
        return None;
    }
    let mut output = events[..first].to_vec();
    let mut cases = BTreeMap::new();
    let mut suffix = Vec::new();
    let mut omit_labels = BTreeSet::new();
    for &end in cuts.range(after + 1..) {
        let span = &events[after..end];
        let head = match span[0] {
            Event::Block(id) | Event::Open(id) => id,
            Event::Close(_) => return None,
        };
        if head != entry
            && let Some(values) = keys.remove(&head)
        {
            cases.insert(output.len(), values);
            omit_labels.insert(head);
            output.extend_from_slice(span);
        } else {
            suffix.extend_from_slice(span);
        }
        after = end;
    }
    // Any ordinary goto to a moved case still needs the local label.
    for &event in events[..first].iter().chain(&events[default..]) {
        if let Event::Block(id) = event {
            for &(target, kind) in routes.get(&id)? {
                if matches!(kind, Transfer::Goto(_)) {
                    omit_labels.remove(&target);
                }
            }
        }
    }
    let mut jumps = keys
        .into_iter()
        .flat_map(|(id, values)| values.into_iter().map(move |k| (k, id)))
        .collect::<Vec<_>>();
    jumps.sort_unstable();
    cases.insert(output.len(), vec![]);
    output.push(events[default]);
    let end = output.len();
    output.extend_from_slice(&suffix);
    let Event::Block(head) = events[first] else {
        return None;
    };
    let dispatch = program.instructions()[program.cfg().block(head).instructions.end - 1].address;
    let mut plan = Switch {
        dispatch,
        events: output,
        omit_labels,
        selector,
        first,
        end,
        cases,
        jumps,
        exits: BTreeMap::new(),
        after_loops: BTreeMap::new(),
    };
    plan.share_follow(&routes, entry);
    plan.after_loops = plan.check(program, events, default, &routes, &protected)?;
    let alternative = plan.sibling(&routes, entry).and_then(|mut other| {
        other.after_loops = other.check(program, events, default, &routes, &protected)?;
        Some(other)
    });
    Some(Choices {
        primary: plan,
        alternative,
    })
}

impl Switch {
    // Moving the first block after a switch can invalidate its breaks.
    pub(super) fn contains_or_follows(&self, i: usize) -> bool {
        (self.first..=self.end).contains(&i)
    }

    pub(super) fn is_boundary(&self, i: usize) -> bool {
        i == self.end || self.cases.contains_key(&i)
    }

    // The last arm executes the original return, including its result
    // contract. Every other arm ends with a return, goto or a closed loop.
    pub fn boundary(
        &self,
        printer: &Printer<'_>,
        names: &Labels,
        code: &mut String,
        indent: &mut usize,
        index: usize,
    ) {
        if index == self.end {
            *indent -= 1;
            line(code, *indent, "}");
            line(code, *indent, "}");
            return;
        }
        let Some(keys) = self.cases.get(&index) else {
            return;
        };
        if index == self.first {
            let selector = printer.expression(&Expr::Register(self.selector));
            line(
                code,
                *indent,
                &format!("switch ((uint64_t){}) {{", selector.child(12)),
            );
            for (key, target) in &self.jumps {
                line(
                    code,
                    *indent,
                    &format!(
                        "case {key:#x}ULL: goto {};{}",
                        names.name(*target),
                        names.note(self.selector, *key)
                    ),
                );
            }
        } else {
            *indent -= 1;
            line(code, *indent, "}");
        }
        if let Some((last, others)) = keys.split_last() {
            for key in others {
                line(
                    code,
                    *indent,
                    &format!("case {key:#x}ULL:{}", names.note(self.selector, *key)),
                );
            }
            line(
                code,
                *indent,
                &format!("case {last:#x}ULL: {{{}", names.note(self.selector, *last)),
            );
        } else {
            line(code, *indent, "default: {");
        }
        *indent += 1;
    }
}

#[cfg(test)]
mod tests;
