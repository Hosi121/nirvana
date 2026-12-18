//! Link whole stretches of the resumable layout. A disjoint loop is one
//! unit at this level, with all of its labels and its original body order.
//! Nothing here authorizes a transfer. The checker independently parses
//! the resulting syntax and visits every edge, including reentry-only CFGs.
use super::*;
use std::cmp::Reverse;

struct Unit {
    header: BlockId,
    begin: usize,
    end: usize,
    is_loop: bool,
}

fn units(events: &[Event]) -> Option<Vec<Unit>> {
    let mut result = Vec::new();
    let mut at = 0;
    while at < events.len() {
        let begin = at;
        let (header, is_loop) = match events[at] {
            Event::Block(id) => (id, false),
            Event::Open(id) => {
                at += 1;
                while matches!(events.get(at), Some(Event::Block(_))) {
                    at += 1;
                }
                if events.get(at) != Some(&Event::Close(id)) {
                    return None;
                }
                (id, true)
            }
            Event::Close(_) => return None,
        };
        at += 1;
        result.push(Unit {
            header,
            begin,
            end: at,
            is_loop,
        });
    }
    Some(result)
}

// Preserve the old fallthroughs and breaks as well as short conditional
// skips that can be printed as if arms. Order the remaining links by the
// number of gotos they remove, then prefer the least shared destination.
pub(super) fn propose(program: &Program, old: &LoopLayout) -> Option<Vec<Event>> {
    let units = units(old.events())?;
    let mut owner = BTreeMap::new();
    for (i, unit) in units.iter().enumerate() {
        for event in &old.events[unit.begin..unit.end] {
            if let Event::Block(id) = *event {
                owner.insert(id, i);
            }
        }
    }
    let mut keep = vec![false; units.len()];
    let mut weights = BTreeMap::new();
    let cfg = program.cfg();
    for (&(from, to), &transfer) in &old.edges {
        let (i, j) = (owner[&from], owner[&to]);
        if i == j {
            continue;
        }
        if matches!(transfer, Transfer::Break | Transfer::Fallthrough) {
            if j != i + 1 {
                return None;
            }
            keep[j] = true;
            continue;
        }
        if !matches!(transfer, Transfer::Goto(_)) || to != units[j].header {
            continue;
        }
        if j > i + 1
            && j - i <= 13
            && cfg.block(from).successors.len() == 2
            && !units[i..=j].iter().any(|u| u.is_loop)
        {
            keep[i + 1..=j].fill(true);
        }
        *weights.entry((i, j)).or_insert(0usize) += 1;
    }
    let mut links = Vec::new();
    for ((i, j), weight) in weights {
        if j == 0 || keep[j] || keep.get(i + 1) == Some(&true) {
            continue;
        }
        let target = cfg.block(units[j].header);
        links.push((
            Reverse(weight),
            target.predecessors.len(),
            i.abs_diff(j),
            i,
            j,
        ));
    }
    links.sort_unstable();
    let mut next = vec![None; units.len()];
    let mut incoming = keep;
    for (i, &connected) in incoming.iter().enumerate().skip(1) {
        if connected {
            next[i - 1] = Some(i);
        }
    }
    let mut changed = false;
    for (_, _, _, i, j) in links {
        if next[i].is_some() || incoming[j] {
            continue;
        }
        // The chosen links form directed paths. Don't close a cycle.
        let mut last = j;
        while let Some(k) = next[last] {
            last = k;
        }
        if last == i {
            continue;
        }
        next[i] = Some(j);
        incoming[j] = true;
        changed = true;
    }
    if !changed {
        return None;
    }
    let mut result = Vec::with_capacity(old.events.len());
    for (head, &connected) in incoming.iter().enumerate() {
        if connected {
            continue;
        }
        let mut at = Some(head);
        while let Some(i) = at {
            let unit = &units[i];
            result.extend_from_slice(&old.events[unit.begin..unit.end]);
            at = next[i];
        }
    }
    (result.len() == old.events.len()).then_some(result)
}
