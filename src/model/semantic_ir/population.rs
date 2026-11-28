//! Recover packed bit sums over immutable values. Intermediate facts concern
//! only the low word; the final shift must observe a full projected product.
use super::*;
use crate::dataflow::value_graph::ValueNode;
use crate::model::ir::{BinaryOp as B, UnaryOp};

pub(super) fn has_kernel(source: &Program) -> bool {
    source.uses_operator(B::Mul) && source.uses_operator(B::Shr) && source.uses_operator(B::And)
}

pub(super) fn collect(
    source: &Program,
    graph: &ValueGraph,
    work: &mut Work,
) -> Option<Vec<Equation>> {
    let mut equations = Vec::new();
    if !has_kernel(source) {
        return Some(equations);
    }
    for block in graph.blocks() {
        let mut matcher = Matcher {
            block,
            work,
            exhausted: false,
            constants: BTreeMap::new(),
        };
        for (result, node) in block.nodes() {
            matcher.spend()?;
            if !matches!(node, ValueNode::Binary(B::Shr, ..)) {
                continue;
            }
            for width in [Width::U64, Width::U32] {
                let matched = matcher.total(result, width);
                if matcher.exhausted {
                    return None;
                }
                let Some((mut input, first_shift)) = matched else {
                    continue;
                };
                let point = block.origin(result)?;
                let input_point = block.origin(first_shift)?;
                if block.order(input_point)? > block.order(point)? {
                    continue;
                }
                // A32-bit write can leave only a projected representative of
                // the original load alive. The operation observes its low word.
                for index in 0..source.register_count() {
                    matcher.spend()?;
                    let available = block.value_before(Reg(index), input_point)?;
                    if matcher.same_word(available, input, width).is_some() {
                        input = available;
                        break;
                    }
                }
                if matcher.exhausted {
                    return None;
                }
                equations.push(Equation {
                    block: block.start(),
                    result,
                    point,
                    input,
                    input_point,
                    operation: SemanticOperation::PopulationCount { width },
                });
                if equations.len() > MAX_CAPTURES {
                    return None;
                }
            }
        }
    }
    Some(equations)
}

struct Matcher<'a> {
    block: &'a BlockValues,
    work: &'a mut Work,
    exhausted: bool,
    constants: BTreeMap<ValueId, Option<u64>>,
}

impl Matcher<'_> {
    fn spend(&mut self) -> Option<()> {
        if self.work.spend(1).is_none() {
            self.exhausted = true;
            return None;
        }
        Some(())
    }

    fn node(&mut self, id: ValueId) -> Option<ValueNode> {
        self.spend()?;
        self.block.node(id)
    }

    fn constant(&mut self, id: ValueId, depth: usize) -> Option<u64> {
        self.spend()?;
        if depth > value_graph::MAX_DEPTH {
            return None;
        }
        if let Some(value) = self.constants.get(&id) {
            return *value;
        }
        let result = match self.node(id)? {
            ValueNode::Constant(n) => Some(n),
            ValueNode::Unary(op, child) => self.constant(child, depth + 1).map(|n| op.evaluate(n)),
            ValueNode::Binary(op, a, b) => self
                .constant(a, depth + 1)
                .zip(self.constant(b, depth + 1))
                .map(|(a, b)| op.evaluate(a, b)),
            _ => None,
        };
        self.constants.insert(id, result);
        result
    }

    /// Peeling is valid only where the consumer observes the low word.
    /// `projected` additionally certifies zero high bits for a later shift.
    fn word(&mut self, mut id: ValueId, width: Width) -> Option<(ValueId, bool)> {
        let mut projected = width == Width::U64;
        for _ in 0..=value_graph::MAX_DEPTH {
            match self.node(id)? {
                ValueNode::Unary(
                    UnaryOp::Extract {
                        start: 0,
                        width: from,
                    },
                    child,
                ) if from == width || from == Width::U64 => {
                    projected |= from == width;
                    id = child;
                }
                ValueNode::Binary(B::And, a, b) => {
                    if self.constant(a, 0) == Some(width.mask()) {
                        projected = true;
                        id = b;
                    } else if self.constant(b, 0) == Some(width.mask()) {
                        projected = true;
                        id = a;
                    } else {
                        return Some((id, projected));
                    }
                }
                _ => return Some((id, projected)),
            }
        }
        None
    }

    fn binary(&mut self, id: ValueId, op: B, width: Width) -> Option<(ValueId, ValueId)> {
        let (id, _) = self.word(id, width)?;
        match self.node(id)? {
            ValueNode::Binary(actual, a, b) if actual == op => Some((a, b)),
            _ => None,
        }
    }

    fn masked(&mut self, id: ValueId, mask: u64, width: Width) -> Option<ValueId> {
        let (a, b) = self.binary(id, B::And, width)?;
        if self.constant(a, 0) == Some(mask) {
            Some(b)
        } else if self.constant(b, 0) == Some(mask) {
            Some(a)
        } else {
            None
        }
    }

    fn shifted(&mut self, id: ValueId, count: u64, width: Width) -> Option<(ValueId, ValueId)> {
        let (root, _) = self.word(id, width)?;
        let ValueNode::Binary(B::Shr, value, amount) = self.node(root)? else {
            return None;
        };
        ((self.constant(amount, 0)? & 63) == count).then_some((value, root))
    }

    fn same_word(&mut self, a: ValueId, b: ValueId, width: Width) -> Option<()> {
        (self.word(a, width)?.0 == self.word(b, width)?.0).then_some(())
    }

    fn pairs(&mut self, id: ValueId, width: Width) -> Option<(ValueId, ValueId)> {
        let (input, correction) = self.binary(id, B::Sub, width)?;
        let shifted = self.masked(correction, width.mask() / 3, width)?;
        let (other, first_shift) = self.shifted(shifted, 1, width)?;
        self.same_word(input, other, width)?;
        Some((self.word(input, width)?.0, first_shift))
    }

    fn quads(&mut self, id: ValueId, width: Width) -> Option<(ValueId, ValueId)> {
        let (a, b) = self.binary(id, B::Add, width)?;
        for (low, high) in [(a, b), (b, a)] {
            let attempt = (|| {
                let low = self.masked(low, width.mask() / 5, width)?;
                let shifted = self.masked(high, width.mask() / 5, width)?;
                let (high, _) = self.shifted(shifted, 2, width)?;
                self.same_word(low, high, width)?;
                self.pairs(low, width)
            })();
            if attempt.is_some() {
                return attempt;
            }
        }
        None
    }

    fn bytes(&mut self, id: ValueId, width: Width) -> Option<(ValueId, ValueId)> {
        let sum = self.masked(id, width.mask() / 17, width)?;
        let (a, b) = self.binary(sum, B::Add, width)?;
        for (low, shifted) in [(a, b), (b, a)] {
            let attempt = (|| {
                let (high, _) = self.shifted(shifted, 4, width)?;
                self.same_word(low, high, width)?;
                self.quads(low, width)
            })();
            if attempt.is_some() {
                return attempt;
            }
        }
        None
    }

    fn total(&mut self, id: ValueId, width: Width) -> Option<(ValueId, ValueId)> {
        let ValueNode::Binary(B::Shr, product, amount) = self.node(id)? else {
            return None;
        };
        if self.constant(amount, 0)? & 63 != u64::from(width.bits() - 8) {
            return None;
        }
        let (product, projected) = self.word(product, width)?;
        if !projected {
            return None;
        }
        let ValueNode::Binary(B::Mul, a, b) = self.node(product)? else {
            return None;
        };
        for (bytes, factor) in [(a, b), (b, a)] {
            if self.constant(factor, 0) == Some(width.mask() / 255)
                && let Some(value) = self.bytes(bytes, width)
            {
                return Some(value);
            }
        }
        None
    }
}
