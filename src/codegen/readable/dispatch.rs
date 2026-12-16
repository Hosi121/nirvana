//! Collapse a decision chain over a single immutable register read. The
//! switch tests the computed PC, never a key inferred from image contents.
use super::*;

pub(super) struct Dispatch<'a> {
    pub selector: Reg,
    pub cases: Vec<(u64, &'a [Node])>,
    pub default: &'a [Node],
}

// An empty step is still present in the verified tree. It has no value or
// memory effect in the entry-only view, which does not observe the PC trace.
fn skip_empty(mut nodes: &[Node]) -> &[Node] {
    while let [Node::Step { assignments, .. }, tail @ ..] = nodes {
        if !assignments.is_empty() {
            break;
        }
        nodes = tail;
    }
    nodes
}

fn arm(nodes: &[Node]) -> bool {
    nodes
        .iter()
        .all(|n| matches!(n, Node::Step { .. } | Node::Return(_) | Node::Evaluate(_)))
}

pub(super) fn recover(root: &Node) -> Option<Dispatch<'_>> {
    let mut selector = None;
    let mut cases = Vec::new();
    let mut keys = BTreeSet::new();
    let mut chain = std::slice::from_ref(root);
    while let [
        Node::If {
            condition: Expr::Binary(op, a, b),
            taken,
            not_taken,
        },
        tail @ ..,
    ] = skip_empty(chain)
    {
        let (reg, key) = match (&**a, &**b) {
            (Expr::Register(reg), Expr::Const(key)) | (Expr::Const(key), Expr::Register(reg)) => {
                (*reg, *key)
            }
            _ => return None,
        };
        if *selector.get_or_insert(reg) != reg || !keys.insert(key) {
            return None;
        }
        // No loop exits in arms: a break must keep its original target.
        let (body, rest) = match op {
            BinaryOp::Eq if tail.is_empty() => (taken.as_slice(), not_taken.as_slice()),
            BinaryOp::Ne if tail.is_empty() => (not_taken.as_slice(), taken.as_slice()),
            // The builder often emits "if (pc != last) return pc;" and
            // puts the last case on the fallthrough.
            BinaryOp::Ne
                if not_taken.is_empty() && matches!(taken.last(), Some(Node::Return(_))) =>
            {
                (tail, taken.as_slice())
            }
            _ => return None,
        };
        if !arm(body) {
            return None;
        }
        cases.push((key, body));
        chain = rest;
    }
    if cases.len() < 3 || !arm(chain) {
        return None;
    }
    Some(Dispatch {
        selector: selector?,
        cases,
        default: chain,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test(value: u64, next: Vec<Node>) -> Node {
        Node::If {
            condition: Expr::binary(BinaryOp::Eq, Expr::Register(Reg(0)), Expr::Const(value)),
            taken: vec![Node::Return(Expr::Const(value))],
            not_taken: next,
        }
    }
    #[test]
    fn only_empty_steps_can_separate_guards() {
        let chain = |node: Node| {
            test(
                1,
                vec![
                    node,
                    test(2, vec![test(3, vec![Node::Return(Expr::Register(Reg(0)))])]),
                ],
            )
        };
        let good = chain(Node::Step {
            address: 1,
            assignments: vec![],
        });
        let result = recover(&good).unwrap();
        assert_eq!(result.cases.len(), 3);
        assert_eq!(result.default, [Node::Return(Expr::Register(Reg(0)))]);
        assert!(
            recover(&chain(Node::Step {
                address: 1,
                assignments: vec![Assignment {
                    destination: Reg(0).into(),
                    value: Expr::Const(3)
                }]
            }))
            .is_none()
        );
        assert!(recover(&chain(Node::Break)).is_none());
        assert!(recover(&test(2, vec![good])).is_none());
    }

    #[test]
    fn terminal_inequality_needs_a_return_before_fallthrough() {
        let chain = |exit| {
            test(
                1,
                vec![test(
                    2,
                    vec![
                        Node::If {
                            condition: Expr::binary(
                                BinaryOp::Ne,
                                Expr::Register(Reg(0)),
                                Expr::Const(3),
                            ),
                            taken: vec![exit],
                            not_taken: vec![],
                        },
                        Node::Return(Expr::Const(42)),
                    ],
                )],
            )
        };
        let good = chain(Node::Return(Expr::Register(Reg(0))));
        let result = recover(&good).unwrap();
        assert_eq!(
            result.cases[2],
            (3, [Node::Return(Expr::Const(42))].as_slice())
        );
        assert!(recover(&chain(Node::Evaluate(Expr::Const(0)))).is_none());
    }
}
