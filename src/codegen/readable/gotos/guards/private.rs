//! Move a short detached return or explicit jump into its sole incoming
//! condition. No duplicated instructions, new destination or scope edge.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::codegen::readable::gotos) struct Arm {
    pub block: BlockId,
    pub invert: bool,
    pub jump: Option<BlockId>,
}

pub(super) struct Detached {
    top: BTreeSet<BlockId>,
    movable: BTreeSet<BlockId>,
}

impl Detached {
    pub fn find(
        layout: &Layout<'_>,
        targets: &impl Fn(BlockId) -> Vec<BlockId>,
        transfer: &impl Fn(BlockId, BlockId) -> Transfer,
    ) -> Self {
        // Keep every loop as an indivisible unit. In particular do not
        // take a no-input edge out of a candidate for refill sharing.
        let mut depth = 0;
        let mut top = BTreeSet::new();
        let mut movable = BTreeSet::new();
        let mut implicit = BTreeSet::new();
        for (i, &event) in layout.events.iter().enumerate() {
            match event {
                Event::Open(_) => depth += 1,
                Event::Close(_) => depth -= 1,
                Event::Block(id) => {
                    if depth == 0 {
                        top.insert(id);
                        if i > 0 && !layout.switch.is_some_and(|s| s.contains_or_follows(i)) {
                            movable.insert(id);
                        }
                    }
                    for dst in targets(id) {
                        if transfer(id, dst) != Transfer::Goto(dst) {
                            implicit.insert(dst);
                        }
                    }
                }
            }
        }
        movable.retain(|id| !implicit.contains(id));
        Self { top, movable }
    }

    // The caller already checked a unique explicit source, labels and
    // the branch's other successor. Resolve the destination's own transfer
    // before placing it in the new location.
    pub fn arm(
        &self,
        program: &Program,
        src: BlockId,
        block: BlockId,
        invert: bool,
        targets: &impl Fn(BlockId) -> Vec<BlockId>,
        transfer: &impl Fn(BlockId, BlockId) -> Transfer,
    ) -> Option<Arm> {
        if src == block || !self.top.contains(&src) || !self.movable.contains(&block) {
            return None;
        }
        let instructions = &program.instructions()[program.cfg().block(block).instructions.clone()];
        if instructions.len() > 8
            || instructions
                .iter()
                .map(|ins| ins.assignments.len())
                .sum::<usize>()
                > 8
        {
            return None;
        }
        let jump = match (&instructions.last()?.control, &targets(block)[..]) {
            (Control::Return(_), []) => None,
            (Control::Next | Control::Jump(_), [dst])
                if transfer(block, *dst) == Transfer::Goto(*dst) =>
            {
                Some(*dst)
            }
            _ => return None,
        };
        Some(Arm {
            block,
            invert,
            jump,
        })
    }
}
