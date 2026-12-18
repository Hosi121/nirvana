//! The checked original order and transfers are shared by all candidate
//! switch layouts. A rendering never feeds its label choices into another.
use super::*;

pub(super) struct Order<'a> {
    pub program: &'a Program,
    pub entry: BlockId,
    pub events: Vec<Event>,
    pub loops: Option<LoopLayout>,
    pub needs_jump: bool,
    layout: Option<GotoLayout>,
    next: BTreeMap<BlockId, Option<BlockId>>,
}

impl<'a> Order<'a> {
    pub fn new(program: &'a Program, region: bool) -> Self {
        let cfg = program.cfg();
        let layout = GotoLayout::compute(program);
        let blocks = layout
            .as_ref()
            .map(|l| l.blocks().to_vec())
            .unwrap_or_else(|| cfg.reachable_blocks().into_iter().collect());
        let entry = layout.as_ref().map_or(cfg.entry(), |l| l.entry());
        let next = blocks
            .iter()
            .enumerate()
            .map(|(i, &id)| (id, blocks.get(i + 1).copied()))
            .collect();
        let mut order = Self {
            program,
            entry,
            layout,
            next,
            events: Vec::new(),
            loops: None,
            needs_jump: false,
        };
        let flat_gotos: usize = blocks
            .iter()
            .map(|&id| {
                order
                    .targets(id)
                    .into_iter()
                    .collect::<BTreeSet<_>>()
                    .iter()
                    .filter(|&&t| Some(t) != order.next[&id])
                    .count()
            })
            .sum();
        order.loops = order
            .layout
            .as_ref()
            .and_then(|flat| {
                LoopLayout::compute(program, flat).or_else(|| {
                    region
                        .then(|| LoopLayout::for_region(program, flat))
                        .flatten()
                })
            })
            .filter(|plan| plan.goto_count() < flat_gotos);
        order.events = order
            .loops
            .as_ref()
            .map(|l| l.events().to_vec())
            .unwrap_or_else(|| blocks.iter().copied().map(Event::Block).collect());
        let first = order.events.iter().find_map(|e| match e {
            Event::Block(id) => Some(*id),
            _ => None,
        });
        order.needs_jump = first != Some(entry);
        order
    }

    pub fn block_at(&self, pc: u64) -> BlockId {
        let id = self
            .program
            .cfg()
            .block_at(pc)
            .expect("validated destination");
        self.layout.as_ref().map_or(id, |l| l.resolve(id))
    }

    pub fn targets(&self, id: BlockId) -> Vec<BlockId> {
        let block = self.program.cfg().block(id);
        let i = &self.program.instructions()[block.instructions.end - 1];
        let next = || self.block_at(i.address + u64::from(i.size));
        match &i.control {
            Control::Next => vec![next()],
            Control::Jump(target) => vec![self.block_at(*target)],
            Control::Branch { target, .. } => vec![self.block_at(*target), next()],
            Control::Return(_) => vec![],
        }
    }

    pub fn transfer(&self, from: BlockId, target: BlockId) -> Transfer {
        if let Some(loops) = &self.loops {
            loops.transfer(from, target).expect("checked source edge")
        } else if self.next[&from] == Some(target) {
            Transfer::Fallthrough
        } else {
            Transfer::Goto(target)
        }
    }
}
