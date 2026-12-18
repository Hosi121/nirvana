//! Separate the path that leaves a loop from the work repeated inside it.
//! The initial shape is a proposal. Re-lower both compact trees by lexical
//! scope and require a one-to-one correspondence after renumbering.
use super::*;
use crate::control_flow::structure_verify::{FlowGraph, FlowNode};

pub(super) fn recover(nodes: &[Node]) -> Option<Vec<Node>> {
    if LoopLabels::analyze(nodes)?.loop_count() == 0 {
        return None;
    }
    let before = FlowGraph::from_nodes(nodes).ok()?;
    if before.nodes().len() > 4096 {
        return None;
    }
    let mut pass = Pass {
        work: 65_536,
        changes: 0,
    };
    let mut proposed = nodes.to_vec();
    pass.visit(&mut proposed, 0)?;
    if pass.changes == 0 {
        return None;
    }
    LoopLabels::analyze(&proposed)?;
    let after = FlowGraph::from_nodes(&proposed).ok()?;
    same_flow(&before, &after).then_some(proposed)
}

// Compare reachable paths in lockstep, including loop anchors, both arms
// of every test and exact source sites. Neither cloning nor merging a
// reachable step is allowed. Never drop an evaluation with an ignored result.
fn same_flow(before: &FlowGraph, after: &FlowGraph) -> bool {
    if before.nodes().len() != after.nodes().len() {
        return false;
    }
    let mut left = vec![None; before.nodes().len()];
    let mut right = vec![None; after.nodes().len()];
    let mut pending = vec![(before.entry(), after.entry())];
    while let Some((a, b)) = pending.pop() {
        if let Some(old) = left[a.index()] {
            if old != b {
                return false;
            }
            continue;
        }
        left[a.index()] = Some(b);
        if right[b.index()].replace(a).is_some() {
            return false;
        }
        use FlowNode::*;
        match (&before.nodes()[a.index()], &after.nodes()[b.index()]) {
            (
                Step {
                    address: x,
                    assignments: u,
                    next: i,
                },
                Step {
                    address: y,
                    assignments: v,
                    next: j,
                },
            ) if x == y && u == v => pending.push((*i, *j)),
            (
                Evaluate {
                    expression: x,
                    next: i,
                },
                Evaluate {
                    expression: y,
                    next: j,
                },
            ) if x == y => pending.push((*i, *j)),
            (
                Branch {
                    condition: x,
                    taken: t,
                    not_taken: f,
                },
                Branch {
                    condition: y,
                    taken: s,
                    not_taken: g,
                },
            ) if x == y => pending.extend([(*t, *s), (*f, *g)]),
            (Jump(i), Jump(j)) => pending.push((*i, *j)),
            (Return(x), Return(y)) if x == y => {}
            _ => return false,
        }
    }
    true
}

struct Pass {
    work: usize,
    changes: usize,
}

impl Pass {
    fn visit(&mut self, nodes: &mut Vec<Node>, depth: usize) -> Option<()> {
        if depth > 64 {
            return None;
        }
        let mut result = Vec::with_capacity(nodes.len());
        for mut node in std::mem::take(nodes) {
            self.work = self.work.checked_sub(1)?;
            match &mut node {
                Node::If {
                    taken, not_taken, ..
                } => {
                    self.visit(taken, depth + 1)?;
                    self.visit(not_taken, depth + 1)?;
                }
                Node::Loop(body) => {
                    self.visit(body, depth + 1)?;
                    let exit = self.exit(body)?;
                    if conditional_tail(body) {
                        self.changes += 1;
                    }
                    if let Some(mut tail) = exit {
                        rebase(&mut tail, 0)?;
                        self.changes += 1;
                        result.push(node);
                        result.append(&mut tail);
                        continue;
                    }
                }
                _ => {}
            }
            result.push(node);
        }
        *nodes = result;
        Some(())
    }

    fn exit(&mut self, body: &mut Vec<Node>) -> Option<Option<Vec<Node>>> {
        let mut last_continue = None;
        for (index, node) in body.iter().enumerate() {
            let mut pending = vec![(node, 0usize)];
            while let Some((node, nested)) = pending.pop() {
                self.work = self.work.checked_sub(1)?;
                match node {
                    Node::Loop(items) => {
                        pending.extend(items.iter().map(|item| (item, nested + 1)))
                    }
                    Node::If {
                        taken, not_taken, ..
                    } => pending.extend(taken.iter().chain(not_taken).map(|item| (item, nested))),
                    // Any existing break to this loop would start running
                    // the proposed exit on another path.
                    Node::Break if nested == 0 => return Some(None),
                    Node::BreakOuter { levels } if *levels == nested => return Some(None),
                    Node::Continue if nested == 0 => last_continue = Some(index),
                    Node::ContinueOuter { levels } if *levels == nested => {
                        last_continue = Some(index)
                    }
                    _ => {}
                }
            }
        }

        // A terminal arm at the head becomes an ordinary loop condition.
        if last_continue != Some(0)
            && let Some(Node::If {
                taken, not_taken, ..
            }) = body.first_mut()
            && not_taken.is_empty()
            && terminal(taken)
        {
            return Some(Some(std::mem::replace(taken, vec![Node::Break])));
        }

        // The repeated work can also be in the first arm. Keep a later
        // guard in place when it follows other work (e.g. a nested loop).
        let Some(index) = last_continue else {
            return Some(None);
        };
        if index + 1 >= body.len() || !terminal(body) {
            return Some(None);
        }
        let Node::If {
            taken, not_taken, ..
        } = &body[index]
        else {
            return Some(None);
        };
        if !not_taken.is_empty() || !matches!(taken.last(), Some(Node::Continue | Node::Return(_)))
        {
            return Some(None);
        }
        let tail = body.split_off(index + 1);
        if index == 0
            && let Node::If {
                taken, not_taken, ..
            } = &mut body[0]
        {
            not_taken.push(Node::Break);
            let repeat = std::mem::take(taken);
            body.extend(repeat);
        } else if let Node::If { not_taken, .. } = &mut body[index] {
            not_taken.push(Node::Break);
        }
        Some(Some(tail))
    }
}

/// With no later transfer, falling off either arm repeats this same loop.
/// Keep the original test and edge polarity for the graph checker. The C
/// printer can invert the condition when the true arm is now empty.
fn conditional_tail(body: &mut Vec<Node>) -> bool {
    let end = body.len() - usize::from(matches!(body.last(), Some(Node::Continue)));
    let Some(at) = body[..end]
        .iter()
        .rposition(|node| !matches!(node, Node::Step { .. } | Node::Evaluate(_)))
    else {
        return false;
    };
    if !(1..=12).contains(&(end - at - 1)) {
        return false;
    }
    let Node::If {
        taken, not_taken, ..
    } = &body[at]
    else {
        return false;
    };
    let skip_taken = matches!(taken.as_slice(), [Node::Continue]) && not_taken.is_empty();
    let skip_other = matches!(not_taken.as_slice(), [Node::Continue]) && taken.is_empty();
    if !skip_taken && !skip_other {
        return false;
    }
    let mut work = body.split_off(at + 1);
    work.truncate(end - at - 1);
    if let Node::If {
        taken, not_taken, ..
    } = &mut body[at]
    {
        if skip_taken {
            taken.clear();
            *not_taken = work;
        } else {
            not_taken.clear();
            *taken = work;
        }
    }
    true
}

fn terminal(nodes: &[Node]) -> bool {
    matches!(
        nodes.last(),
        Some(Node::Return(_) | Node::BreakOuter { .. } | Node::ContinueOuter { .. })
    )
}

// Leaving one lexical loop removes exactly one level from transfers to
// its ancestors. Transfers local to loops inside the tail stay local.
fn rebase(nodes: &mut [Node], nested: usize) -> Option<()> {
    for node in nodes {
        match node {
            Node::If {
                taken, not_taken, ..
            } => {
                rebase(taken, nested)?;
                rebase(not_taken, nested)?;
            }
            Node::Loop(body) => rebase(body, nested + 1)?,
            Node::Break | Node::Continue if nested == 0 => return None,
            Node::BreakOuter { levels } | Node::ContinueOuter { levels } => {
                if *levels == nested {
                    return None;
                }
                if *levels > nested {
                    *levels -= 1;
                    if *levels == 0 {
                        *node = if matches!(node, Node::BreakOuter { .. }) {
                            Node::Break
                        } else {
                            Node::Continue
                        };
                    }
                }
            }
            _ => {}
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use Node::*;

    fn guard(taken: Vec<Node>) -> Node {
        If {
            condition: Expr::Register(Reg(0)),
            taken,
            not_taken: vec![],
        }
    }

    fn step(pc: u64) -> Node {
        Step {
            address: pc,
            assignments: vec![Assignment {
                destination: Place::Register(Reg(1)),
                value: Expr::load(Expr::Const(pc), Width::U8),
            }],
        }
    }

    #[test]
    fn short_conditional_suffix_keeps_its_actions_and_loop_destination() {
        for explicit in [false, true] {
            for inverted in [false, true] {
                let work = vec![step(9), Evaluate(Expr::load(Expr::Const(42), Width::U32))];
                let mut test = guard(vec![Continue]);
                if inverted
                    && let If {
                        taken, not_taken, ..
                    } = &mut test
                {
                    std::mem::swap(taken, not_taken);
                }
                let mut body = vec![step(1), test];
                body.extend(work.clone());
                if explicit {
                    body.push(Continue);
                }
                let result = recover(&[Loop(body)]).unwrap();
                let Loop(body) = &result[0] else { panic!() };
                let [
                    _,
                    If {
                        taken, not_taken, ..
                    },
                ] = &body[..]
                else {
                    panic!()
                };
                let (skip, keep) = if inverted {
                    (not_taken, taken)
                } else {
                    (taken, not_taken)
                };
                assert!(skip.is_empty());
                assert_eq!(*keep, work);
            }
        }
    }

    #[test]
    fn keep_a_long_or_branching_suffix_and_a_continue_with_effects() {
        for body in [
            vec![guard(vec![Continue]), step(2), guard(vec![Break])],
            vec![guard(vec![step(3), Continue]), step(2)],
            std::iter::once(guard(vec![Continue]))
                .chain((0..13).map(step))
                .collect(),
        ] {
            assert!(recover(&[Loop(body), Return(Expr::Const(0))]).is_none());
        }
    }

    #[test]
    fn extract_a_return_or_an_outer_continue_without_copying_the_tail() {
        let outer = ContinueOuter { levels: 1 };
        let result = Return(Expr::Const(23));
        let exit = vec![step(3), guard(vec![outer]), result.clone()];
        let input = vec![Loop(vec![
            step(1),
            Loop(vec![guard(exit), step(2), Continue]),
        ])];
        let output = recover(&input).unwrap();
        assert_eq!(
            output,
            [
                Loop(vec![
                    step(1),
                    Loop(vec![guard(vec![Break]), step(2), Continue]),
                    step(3),
                    If {
                        condition: Expr::Register(Reg(0)),
                        taken: vec![Continue],
                        not_taken: vec![Break]
                    },
                ]),
                result
            ]
        );
        assert!(!LoopLabels::analyze(&output).unwrap().has_transfers());
    }

    #[test]
    fn extract_opposite_arm_and_rebase_only_the_escaped_level() {
        let exit = vec![step(5), ContinueOuter { levels: 2 }];
        let mut body = vec![guard(vec![step(3), Continue])];
        body.extend(exit);
        let nodes = [Loop(vec![step(1), Loop(vec![step(2), Loop(body)])])];
        let output = recover(&nodes).unwrap();
        assert_eq!(
            output,
            [Loop(vec![
                step(1),
                Loop(vec![
                    step(2),
                    Loop(vec![
                        If {
                            condition: Expr::Register(Reg(0)),
                            taken: vec![],
                            not_taken: vec![Break]
                        },
                        step(3),
                        Continue,
                    ]),
                    step(5),
                    ContinueOuter { levels: 1 }
                ])
            ])]
        );
    }

    #[test]
    fn do_not_run_a_returning_path_on_an_existing_break() {
        for competing in [Break, Loop(vec![BreakOuter { levels: 1 }])] {
            let nodes = [
                Loop(vec![
                    guard(vec![step(1), Return(Expr::Const(0))]),
                    competing,
                ]),
                Return(Expr::Const(1)),
            ];
            assert!(recover(&nodes).is_none());
        }
        let nodes = [Loop(vec![
            guard(vec![Continue, Return(Expr::Const(0))]),
            step(2),
        ])];
        assert!(recover(&nodes).is_none());
    }

    #[test]
    fn reject_a_retargeted_arm_reordered_steps_or_a_changed_evaluation() {
        let ignored = Evaluate(Expr::load(Expr::Const(5), Width::U64));
        let view = |a, b, c, d| {
            FlowGraph::from_nodes(&[Loop(vec![guard(vec![a, b, c, d]), step(4)])]).unwrap()
        };
        let graph = view(step(1), step(2), ignored.clone(), Return(Expr::Const(6)));
        assert!(same_flow(&graph, &graph));
        for candidate in [
            view(step(2), step(1), ignored.clone(), Return(Expr::Const(6))),
            view(
                step(1),
                step(2),
                Evaluate(Expr::Const(5)),
                Return(Expr::Const(6)),
            ),
            view(step(1), step(2), ignored.clone(), Return(Expr::Const(7))),
        ] {
            assert!(!same_flow(&graph, &candidate));
        }
        let branch = |a, b| {
            FlowGraph::from_nodes(&[
                Loop(vec![If {
                    condition: Expr::Const(0),
                    taken: vec![a],
                    not_taken: vec![b],
                }]),
                Return(Expr::Const(0)),
            ])
            .unwrap()
        };
        assert!(!same_flow(
            &branch(Break, Continue),
            &branch(Continue, Break)
        ));
    }
}
