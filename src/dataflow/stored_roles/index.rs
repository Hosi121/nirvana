//! Index actual MIR regions, SSA definitions and unambiguous stack reads.
use super::*;

pub(super) struct Index<'a> {
    pub(super) function: &'a Function,
    pub(super) bindings: BTreeMap<ValueId, &'a Binding>,
    pub(super) kinds: BTreeMap<ValueId, ValueRole>,
    pub(super) definitions: BTreeMap<ssa::ValueId, ValueId>,
    pub(super) stores: BTreeMap<ssa::Site, ValueId>,
    pub(super) loads: BTreeMap<ValueId, StackLocation>,
}

impl<'a> Index<'a> {
    pub(super) fn build(
        function: &'a Function,
        source: &Program,
        stack: &StackAnalysis,
        work: &mut Work,
    ) -> Option<Self> {
        let mut index = Self {
            function,
            bindings: BTreeMap::new(),
            kinds: BTreeMap::new(),
            definitions: BTreeMap::new(),
            stores: BTreeMap::new(),
            loads: BTreeMap::new(),
        };
        for result in function.result_origins().ok()?.records() {
            work.spend(1)?;
            let role = match result.kind {
                ResultKind::PopulationCount => ValueRole::BitCount,
                ResultKind::LeadingZeros(_) => ValueRole::LeadingZeros,
                ResultKind::TrailingZeros(_) => ValueRole::TrailingZeros,
                ResultKind::UnsignedQuotient | ResultKind::SignedQuotient => ValueRole::Quotient,
                ResultKind::UnsignedRemainder | ResultKind::SignedRemainder => ValueRole::Remainder,
            };
            index.kinds.insert(result.value, role);
        }
        let mut pending = Vec::<&Region>::new();
        let reachable: BTreeSet<_> = function.ssa().blocks.iter().map(|b| b.start).collect();
        for block in function.blocks() {
            work.spend(1)?;
            if !reachable.contains(&block.address) {
                continue;
            }
            for step in &block.steps {
                for (assignment, statement) in step.statements.iter().enumerate() {
                    work.spend(1)?;
                    match statement {
                        Statement::WriteStorage { version, value, .. } => {
                            index.definitions.insert((*version)?, value.result);
                            pending.push(value);
                        }
                        Statement::Store { address, value, .. } => {
                            index.stores.insert(
                                ssa::Site {
                                    instruction: step.address,
                                    assignment: Some(assignment),
                                },
                                value.result,
                            );
                            pending.extend([address, value]);
                        }
                    }
                }
            }
            match &block.terminator {
                crate::middle_ir::Terminator::Return(value) => pending.push(value),
                crate::middle_ir::Terminator::Branch { condition, .. } => pending.push(condition),
                _ => {}
            }
        }
        let mut memory_counts = BTreeMap::<ssa::Site, usize>::new();
        let mut loads = Vec::new();
        while let Some(region) = pending.pop() {
            work.spend(region.bindings.len() + 1)?;
            for binding in &region.bindings {
                if index.bindings.insert(binding.id, binding).is_some() {
                    return None;
                }
                match &binding.operation {
                    Operation::Load { width, .. } | Operation::KnownLoad { width, .. } => {
                        *memory_counts.entry(binding.origin.site).or_default() += 1;
                        loads.push((binding.id, binding.origin.site, *width));
                    }
                    Operation::CheckMemory { .. } => {
                        *memory_counts.entry(binding.origin.site).or_default() += 1;
                    }
                    Operation::Select {
                        taken, not_taken, ..
                    } => pending.extend([taken, not_taken]),
                    _ => {}
                }
            }
        }
        let assignments: BTreeMap<_, _> = source
            .instructions()
            .iter()
            .map(|i| (i.address, i.assignments.len()))
            .collect();
        let mut known = BTreeMap::<ssa::Site, Vec<StackLocation>>::new();
        for access in stack.accesses() {
            work.spend(1)?;
            if access.kind != AccessKind::Read {
                continue;
            }
            let count = *assignments.get(&access.instruction)?;
            let site = ssa::Site {
                instruction: access.instruction,
                assignment: (access.assignment < count).then_some(access.assignment),
            };
            known.entry(site).or_default().push(StackLocation {
                offset: access.offset,
                width: access.width,
            });
        }
        for (value, site, width) in loads {
            work.spend(1)?;
            if memory_counts.get(&site) != Some(&1) {
                continue;
            }
            if let Some(locations) = known.get(&site)
                && let [location] = locations.as_slice()
                && location.width == width
            {
                index.loads.insert(value, *location);
            }
        }
        Some(index)
    }
}
