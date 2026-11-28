//! Nonexpanding, width-aware expression presentation.
//!
//! This does not rewrite executable IR. Callers must supply unsigned storage
//! widths which fit every value a register can hold at this presentation site.
//! Arithmetic remains modulo 2^64. No load is discarded, duplicated, reordered,
//! or moved across a lazy select, even when its successful value is known zero.

use crate::model::ir::{BinaryOp as B, Expr, Reg, UnaryOp, Width};

const MAX_NODES: usize = 65_536;
const MAX_DEPTH: usize = 128;

/// Normalize using honest bounds on register values. Oversized/deep inputs are
/// returned unchanged. Validation and fallback copying are iterative; recursive
/// normalization runs only after its depth and node count have been checked.
pub fn normalize(expression: &Expr, width: impl Fn(Reg) -> Width) -> Expr {
    if !bounded(expression) {
        return copy_iterative(expression);
    }
    visit(expression, &width).expression
}

fn bounded(expression: &Expr) -> bool {
    let mut pending = vec![(expression, 0usize)];
    let mut nodes = 0usize;
    while let Some((expression, depth)) = pending.pop() {
        nodes += 1;
        if nodes > MAX_NODES || depth > MAX_DEPTH {
            return false;
        }
        match expression {
            Expr::Const(_) | Expr::Register(_) => {}
            Expr::Unary(_, value) => pending.push((value, depth + 1)),
            Expr::Binary(_, left, right) => {
                pending.push((right, depth + 1));
                pending.push((left, depth + 1));
            }
            Expr::Load { address, .. } | Expr::CheckMemory { address, .. } => {
                pending.push((address, depth + 1))
            }
            Expr::Select {
                condition,
                taken,
                not_taken,
            } => {
                pending.push((not_taken, depth + 1));
                pending.push((taken, depth + 1));
                pending.push((condition, depth + 1));
            }
        }
    }
    true
}

struct Value {
    expression: Expr,
    possible: u64,
    pure: bool,
}

impl Value {
    fn constant(value: u64) -> Self {
        Self {
            expression: Expr::Const(value),
            possible: value,
            pure: true,
        }
    }

    fn number(&self) -> Option<u64> {
        if let Expr::Const(value) = self.expression {
            Some(value)
        } else {
            None
        }
    }
}

fn visit(expression: &Expr, width: &impl Fn(Reg) -> Width) -> Value {
    match expression {
        Expr::Unary(op, value) => {
            let value = visit(value, width);
            if value.pure
                && let Some(n) = value.number()
            {
                return Value::constant(op.evaluate(n));
            }
            if *op == UnaryOp::PopulationCount {
                let maximum = value.possible.count_ones();
                let bits = u32::BITS - maximum.leading_zeros();
                return Value {
                    expression: Expr::unary(*op, value.expression),
                    possible: (1u64 << bits) - 1,
                    pure: value.pure,
                };
            }
            if let UnaryOp::CountLeadingZeros(from) | UnaryOp::CountTrailingZeros(from) = *op {
                let bits = u32::BITS - from.bits().leading_zeros();
                return Value {
                    expression: Expr::unary(*op, value.expression),
                    possible: (1u64 << bits) - 1,
                    pure: value.pure,
                };
            }
            if let UnaryOp::Extract {
                start,
                width: slice_width,
            } = *op
            {
                if start == 0 && value.possible & !slice_width.mask() == 0 {
                    return value;
                }
                let possible = op.evaluate(value.possible);
                return Value {
                    expression: Expr::unary(*op, value.expression),
                    possible,
                    pure: value.pure,
                };
            }
            let UnaryOp::SignExtend(from) = *op else {
                unreachable!()
            };
            if from == Width::U64 {
                return value;
            }
            let sign = 1u64 << (from.bits() - 1);
            if value.possible & !from.mask() == 0 && value.possible & sign == 0 {
                return value;
            }
            let possible = if value.possible & sign != 0 {
                (value.possible & from.mask()) | !from.mask()
            } else {
                value.possible & from.mask()
            };
            Value {
                expression: Expr::unary(*op, value.expression),
                possible,
                pure: value.pure,
            }
        }
        Expr::Const(value) => Value::constant(*value),
        Expr::Register(reg) => Value {
            expression: Expr::Register(*reg),
            possible: width(*reg).mask(),
            pure: true,
        },
        Expr::CheckMemory { address, check } => {
            let address = visit(address, width);
            Value {
                expression: Expr::check_memory(address.expression, *check),
                possible: address.possible,
                pure: false,
            }
        }
        Expr::Load {
            address,
            width: load_width,
        } => Value {
            expression: Expr::load(visit(address, width).expression, *load_width),
            possible: load_width.mask(),
            pure: false,
        },
        Expr::Binary(op, left, right) => {
            let left = visit(left, width);
            let right = visit(right, width);
            if matches!(op, B::Eq | B::Ne) {
                for (difference, zero) in [(&left, &right), (&right, &left)] {
                    if zero.number() == Some(0)
                        && let Some((projection, a, b)) =
                            projected_difference(&difference.expression)
                    {
                        // Equality of a low-word difference is equality of the
                        // projected operands. Each operand still executes once
                        // and in order, including checked reads and lazy arms.
                        return binary(
                            *op,
                            projection.apply(visit(a, width)),
                            projection.apply(visit(b, width)),
                        );
                    }
                }
            }
            binary(*op, left, right)
        }
        Expr::Select {
            condition,
            taken,
            not_taken,
        } => {
            let condition = visit(condition, width);
            let taken = visit(taken, width);
            let not_taken = visit(not_taken, width);
            let pure = condition.pure && taken.pure && not_taken.pure;
            let possible = taken.possible | not_taken.possible;
            if pure {
                if let Some(condition) = condition.number() {
                    return if condition != 0 { taken } else { not_taken };
                }
                if possible == 0 {
                    return Value::constant(0);
                }
                if taken.expression == not_taken.expression {
                    return taken;
                }
            }
            Value {
                expression: Expr::select(
                    condition.expression,
                    taken.expression,
                    not_taken.expression,
                ),
                possible,
                pure,
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Projection {
    Mask(u64),
    Extract(Width),
}

impl Projection {
    fn apply(self, value: Value) -> Value {
        match self {
            Self::Mask(mask) => binary(B::And, value, Value::constant(mask)),
            Self::Extract(width) if value.possible & !width.mask() == 0 => value,
            Self::Extract(width) => Value {
                expression: Expr::unary(UnaryOp::Extract { start: 0, width }, value.expression),
                possible: value.possible & width.mask(),
                pure: value.pure,
            },
        }
    }
}

fn projected_difference(expression: &Expr) -> Option<(Projection, &Expr, &Expr)> {
    let (projection, difference) = match expression {
        Expr::Unary(UnaryOp::Extract { start: 0, width }, difference) => {
            (Projection::Extract(*width), &**difference)
        }
        Expr::Binary(B::And, a, b) => {
            let (mask, difference) = match (&**a, &**b) {
                (Expr::Const(mask), difference) | (difference, Expr::Const(mask)) => {
                    (*mask, difference)
                }
                _ => return None,
            };
            // Subtraction modulo 2^k has a zero residue iff the operand
            // residues agree. A mask with holes does not have this property.
            if mask == 0 || mask & mask.wrapping_add(1) != 0 {
                return None;
            }
            (Projection::Mask(mask), difference)
        }
        _ => return None,
    };
    let Expr::Binary(B::Sub, a, b) = difference else {
        return None;
    };
    Some((projection, a, b))
}

fn binary(op: B, left: Value, right: Value) -> Value {
    let a = left.number();
    let b = right.number();
    if let (Some(a), Some(b)) = (a, b) {
        return Value::constant(fold(op, a, b));
    }
    let pure = left.pure && right.pure;
    let possible = possible(op, left.possible, right.possible, b);
    if let B::Insert { start, width } = op {
        if start >= 64 && right.pure {
            return left;
        }
        // A low-word overwrite observes no old bits when their possible mask
        // fits entirely inside the field. Drop only a pure old operand; the
        // incoming value and any checked loads remain once at the same site.
        if start == 0 && left.pure && left.possible & !width.mask() == 0 {
            if right.possible & !width.mask() == 0 {
                return right;
            }
            return Value {
                expression: Expr::unary(UnaryOp::Extract { start: 0, width }, right.expression),
                possible: right.possible & width.mask(),
                pure: right.pure,
            };
        }
    }
    // Width normalization can expose identities which were hidden behind a
    // mask. Fold before dependency collection (and before C can diagnose a
    // tautological self-comparison). Equal loads still execute independently.
    if pure && left.expression == right.expression {
        match op {
            B::Sub | B::Xor | B::Ne | B::Ult => return Value::constant(0),
            B::Eq | B::Ule => return Value::constant(1),
            B::And | B::Or => return left,
            _ => {}
        }
    }
    if possible == 0 && pure {
        return Value::constant(0);
    }
    // Masks can expose an adjacent scale after executable-IR simplification.
    // An outer power of two preserves the existing possible-bit bound; checked
    // constants keep this one-pass rewrite nonexpanding and idempotent.
    if op == B::Mul
        && let Some(scale) = b
        && scale > 1
        && scale.is_power_of_two()
        && let Expr::Binary(B::Mul, _, factor) = &left.expression
        && let Expr::Const(factor) = **factor
        && let Some(combined) = factor.checked_mul(scale)
    {
        let Expr::Binary(_, value, _) = left.expression else {
            unreachable!()
        };
        return Value {
            expression: Expr::binary(B::Mul, *value, Expr::Const(combined)),
            possible,
            pure,
        };
    }
    match op {
        B::And => {
            if let Some(mask) = b {
                if left.possible & !mask == 0 {
                    return left;
                }
                return Value {
                    expression: Expr::binary(
                        op,
                        left.expression,
                        Expr::Const(mask & left.possible),
                    ),
                    possible,
                    pure,
                };
            }
            if let Some(mask) = a {
                if right.possible & !mask == 0 {
                    return right;
                }
                return Value {
                    expression: Expr::binary(
                        op,
                        Expr::Const(mask & right.possible),
                        right.expression,
                    ),
                    possible,
                    pure,
                };
            }
        }
        B::Add | B::Or | B::Xor if a == Some(0) => return right,
        B::Add | B::Sub | B::Or | B::Xor if b == Some(0) => return left,
        B::Mul if a == Some(1) => return right,
        B::Mul if b == Some(1) => return left,
        B::Or if a == Some(u64::MAX) && right.pure => return left,
        B::Or if b == Some(u64::MAX) && left.pure => return right,
        B::Shl | B::Shr => {
            if let Some(count) = b {
                if count & 63 == 0 {
                    return left;
                }
                return Value {
                    expression: Expr::binary(op, left.expression, Expr::Const(count & 63)),
                    possible,
                    pure,
                };
            }
        }
        _ => {}
    }
    let expression = Expr::binary(op, left.expression, right.expression);
    // Width normalization exposes flag combinations such as LT | EQ. Fold
    // these before dependency collection and allocation, using the same pure
    // boolean identities as executable-IR simplification.
    let expression = if pure
        && (matches!(op, B::Eq | B::Ne | B::Ult | B::Ule)
            || matches!(op, B::Or | B::Xor) && possible <= 1)
    {
        crate::transform::simplify::simplify(&expression)
    } else {
        expression
    };
    // The certificate covers this raw pure tree, independently of storage
    // widths. A numeric remainder bound needs its complete low-bit hull:
    // values <= 9 can contain bits 0..3, rather than only the bits in 9.
    let possible = if pure && op == B::Sub {
        crate::transform::remainder_expr::recognize(&expression)
            .map_or(possible, |view| possible & low_mask(view.maximum_remainder))
    } else {
        possible
    };
    Value {
        expression,
        possible,
        pure,
    }
}

fn low_mask(maximum: u64) -> u64 {
    if maximum == 0 {
        0
    } else {
        u64::MAX >> maximum.leading_zeros()
    }
}

fn possible(op: B, left: u64, right: u64, count: Option<u64>) -> u64 {
    match op {
        B::Insert { .. } => op.evaluate(left, right),
        B::And => left & right,
        B::Or | B::Xor => left | right,
        B::Eq | B::Ne | B::Ult | B::Ule => 1,
        B::Add if left == 0 => right,
        B::Add | B::Sub if right == 0 => left,
        B::Add => left.checked_add(right).map_or(u64::MAX, low_mask),
        B::Sub => u64::MAX,
        B::Mul => left.checked_mul(right).map_or(u64::MAX, low_mask),
        B::UMulHigh => low_mask(((u128::from(left) * u128::from(right)) >> 64) as u64),
        B::SMulHigh | B::SDiv => u64::MAX,
        B::SRem => {
            if left >> 63 == 0 {
                low_mask(left)
            } else {
                u64::MAX
            }
        }
        B::UDiv => count
            .filter(|n| *n != 0)
            .map_or(u64::MAX, |n| low_mask(left / n)),
        B::URem => count.map_or(low_mask(left), |n| {
            if n == 0 {
                left
            } else {
                low_mask(left.min(n - 1))
            }
        }),
        B::AShr if left >> 63 != 0 => u64::MAX,
        B::Shl => count.map_or(if left == 0 { 0 } else { u64::MAX }, |count| {
            left.wrapping_shl((count & 63) as u32)
        }),
        B::Shr | B::AShr => count.map_or(low_mask(left), |count| {
            left.wrapping_shr((count & 63) as u32)
        }),
    }
}

fn fold(op: B, left: u64, right: u64) -> u64 {
    op.evaluate(left, right)
}

// Expr's derived Clone is recursive. A rejected input may be deeper than the
// normalization limit, so reconstruct its unchanged shape with explicit stacks.
fn copy_iterative(expression: &Expr) -> Expr {
    enum Task<'a> {
        Visit(&'a Expr),
        Unary(UnaryOp),
        Binary(B),
        Load(Width),
        CheckMemory(crate::model::ir::MemoryCheck),
        Select,
    }
    let mut pending = vec![Task::Visit(expression)];
    let mut built = Vec::new();
    while let Some(task) = pending.pop() {
        match task {
            Task::Visit(expression) => match expression {
                Expr::Const(value) => built.push(Expr::Const(*value)),
                Expr::Register(reg) => built.push(Expr::Register(*reg)),
                Expr::Unary(op, value) => {
                    pending.push(Task::Unary(*op));
                    pending.push(Task::Visit(value));
                }
                Expr::Binary(op, left, right) => {
                    pending.push(Task::Binary(*op));
                    pending.push(Task::Visit(right));
                    pending.push(Task::Visit(left));
                }
                Expr::Load { address, width } => {
                    pending.push(Task::Load(*width));
                    pending.push(Task::Visit(address));
                }
                Expr::CheckMemory { address, check } => {
                    pending.push(Task::CheckMemory(*check));
                    pending.push(Task::Visit(address));
                }
                Expr::Select {
                    condition,
                    taken,
                    not_taken,
                } => {
                    pending.push(Task::Select);
                    pending.push(Task::Visit(not_taken));
                    pending.push(Task::Visit(taken));
                    pending.push(Task::Visit(condition));
                }
            },
            Task::Binary(op) => {
                let right = built.pop().expect("visited right operand");
                let left = built.pop().expect("visited left operand");
                built.push(Expr::binary(op, left, right));
            }
            Task::Unary(op) => {
                let value = built.pop().expect("visited unary operand");
                built.push(Expr::unary(op, value));
            }
            Task::Load(width) => {
                let address = built.pop().expect("visited load address");
                built.push(Expr::load(address, width));
            }
            Task::CheckMemory(check) => {
                let address = built.pop().expect("visited checked address");
                built.push(Expr::check_memory(address, check));
            }
            Task::Select => {
                let not_taken = built.pop().expect("visited not-taken arm");
                let taken = built.pop().expect("visited taken arm");
                let condition = built.pop().expect("visited select condition");
                built.push(Expr::select(condition, taken, not_taken));
            }
        }
    }
    built.pop().expect("visited root")
}
