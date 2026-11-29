//! Anchored purpose propagation through exact, nonoverlapping stack cells.
//! Each round uses the preceding immutable catalog. This supplies names only;
//! unresolved alias writes keep their original executable memory behavior.
use super::*;

pub(super) struct Catalog {
    pub(super) cells: Vec<CellRole>,
    pub(super) unresolved_writes: usize,
}

impl Catalog {
    pub(super) fn build(
        source: &Program,
        stack: &StackAnalysis,
        index: &Index<'_>,
        work: &mut Work,
    ) -> Option<Self> {
        let mut stores = BTreeMap::<StackLocation, Vec<ValueId>>::new();
        let mut unresolved_writes = 0;
        for block in source.cfg().reachable_blocks() {
            for instruction in
                &source.instructions()[source.cfg().block(block).instructions.clone()]
            {
                for (assignment, value) in instruction.assignments.iter().enumerate() {
                    work.spend(1)?;
                    let Place::Memory { address, width } = &value.destination else {
                        continue;
                    };
                    let Some(offset) =
                        stack.offset_before(instruction.address, assignment, address)
                    else {
                        unresolved_writes += 1;
                        continue;
                    };
                    let location = StackLocation {
                        offset,
                        width: *width,
                    };
                    end(location)?;
                    let site = ssa::Site {
                        instruction: instruction.address,
                        assignment: Some(assignment),
                    };
                    stores
                        .entry(location)
                        .or_default()
                        .push(*index.stores.get(&site)?);
                    if stores.len() > MAX_CELLS {
                        return None;
                    }
                }
            }
        }
        let mut starts = BTreeMap::<i64, Vec<StackLocation>>::new();
        for &location in stores.keys() {
            starts.entry(location.offset).or_default().push(location);
        }
        let mut eligible = Vec::new();
        for (&location, roots) in &stores {
            let mut exact = true;
            for (_, candidates) in starts.range(location.offset.saturating_sub(7)..end(location)?) {
                for &candidate in candidates {
                    work.spend(1)?;
                    if candidate != location && end(candidate)? > location.offset {
                        exact = false;
                    }
                }
            }
            if exact {
                eligible.push((location, roots));
            }
        }
        let mut known = BTreeMap::new();
        let mut cells = Vec::new();
        let mut round = 0;
        loop {
            let mut added = Vec::new();
            {
                let mut resolver = Resolver::new(index, Some(&known), work);
                for &(location, roots) in &eligible {
                    resolver.work.spend(1)?;
                    if known.contains_key(&location) {
                        continue;
                    }
                    let mut purpose = None;
                    let mut constants = false;
                    let mut compatible = true;
                    for &root in roots {
                        match resolver.resolve(Key::Value(root), 0)? {
                            Hint::Role(role) => {
                                if purpose.is_some_and(|previous| previous != role) {
                                    compatible = false;
                                    break;
                                }
                                purpose = Some(role);
                            }
                            Hint::Constant(value) if value <= 64 => constants = true,
                            _ => {
                                compatible = false;
                                break;
                            }
                        }
                    }
                    let Some(role) = purpose else {
                        continue;
                    };
                    if compatible
                        && (!constants
                            || matches!(
                                role,
                                ValueRole::BitCount
                                    | ValueRole::LeadingZeros
                                    | ValueRole::TrailingZeros
                            ))
                    {
                        added.push(CellRole {
                            location,
                            role,
                            stores: roots.len(),
                            anchor_round: round,
                        });
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            for cell in added {
                known.insert(cell.location, cell.role);
                cells.push(cell);
            }
            round += 1;
        }
        cells.sort_by_key(|cell| cell.location);
        Some(Self {
            cells,
            unresolved_writes,
        })
    }
}
