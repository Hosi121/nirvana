//! Naming hints from semantic results stored in exact stack-relative cells.
//!
//! A role describes the purpose of a value or location. Unknown alias writes
//! can change a later load arbitrarily; this view never supplies value bounds,
//! memory equality, ownership, allocation constraints or a source identity.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::dataflow::{
    ssa, stack::StackAnalysis, stack_values::StackLocation, value_role::ValueRole,
};
use crate::model::{
    ir::{AccessKind, BinaryOp, Place, Program, Reg, UnaryOp, Width},
    middle_ir::{Binding, Function, Operation, Pure, Region, ResultKind, Statement, ValueId},
};

mod index;
mod resolve;
use index::Index;
use resolve::{Hint, Key, Resolver};

const MAX_WORK: usize = 2_000_000;
const MAX_CELLS: usize = 4_096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CellRole {
    pub location: StackLocation,
    pub role: ValueRole,
    pub stores: usize,
}

#[derive(Debug)]
pub struct StoredRoles<'a> {
    source: &'a Program,
    cells: Vec<CellRole>,
    registers: BTreeMap<usize, ValueRole>,
    unresolved_writes: usize,
}

impl<'a> StoredRoles<'a> {
    pub fn source(&self) -> &'a Program {
        self.source
    }
    pub fn cells(&self) -> &[CellRole] {
        &self.cells
    }
    pub fn unresolved_writes(&self) -> usize {
        self.unresolved_writes
    }
    pub fn role(&self, register: Reg) -> Option<ValueRole> {
        self.registers.get(&register.0).copied()
    }

    /// All definitions of all members must agree. The caller supplies members
    /// of a final C group; this hint never authorizes sharing that storage.
    pub fn group_role(&self, registers: &[Reg]) -> Option<ValueRole> {
        let role = self.role(*registers.first()?)?;
        registers
            .iter()
            .all(|&r| self.role(r) == Some(role))
            .then_some(role)
    }

    pub fn analyze(source: &'a Program, stack_register: Reg) -> Option<Self> {
        let function = Function::from_low(source).ok()?;
        let stack = StackAnalysis::try_analyze(source, stack_register)?;
        let mut work = Work(MAX_WORK);
        let index = Index::build(&function, source, &stack, &mut work)?;
        let mut stores = Vec::new();
        let mut cells = BTreeMap::<StackLocation, Option<ValueRole>>::new();
        let mut unresolved_writes = 0;
        {
            let mut resolver = Resolver::new(&index, None, &mut work);
            for block in source.cfg().reachable_blocks() {
                for instruction in
                    &source.instructions()[source.cfg().block(block).instructions.clone()]
                {
                    for (assignment, value) in instruction.assignments.iter().enumerate() {
                        resolver.work.spend(1)?;
                        let Place::Memory { address, width } = &value.destination else {
                            continue;
                        };
                        let site = ssa::Site {
                            instruction: instruction.address,
                            assignment: Some(assignment),
                        };
                        let root = *index.stores.get(&site)?;
                        let hint = resolver.resolve(Key::Value(root), 0)?;
                        let role = match hint {
                            Hint::Role(role) => Some(role),
                            _ => None,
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
                        stores.push((location, role));
                        if let Some(role) = role {
                            let entry = cells.entry(location).or_insert(Some(role));
                            if *entry != Some(role) {
                                *entry = None;
                            }
                            if cells.len() > MAX_CELLS {
                                return None;
                            }
                        }
                    }
                }
            }
        }
        let mut starts = BTreeMap::<i64, Vec<StackLocation>>::new();
        for &location in cells.keys() {
            starts.entry(location.offset).or_default().push(location);
        }
        let mut store_counts = BTreeMap::<StackLocation, usize>::new();
        for &(location, role) in &stores {
            work.spend(1)?;
            // Scalar cells are at most8bytes wide. Query only possible overlap
            // starts; reject signed interval wrap rather than infer a purpose.
            for (_, candidates) in starts.range(location.offset.saturating_sub(7)..end(location)?) {
                for &candidate in candidates {
                    work.spend(1)?;
                    if end(candidate)? <= location.offset {
                        continue;
                    }
                    let value = cells.get_mut(&candidate)?;
                    if candidate != location || role != *value {
                        *value = None;
                    } else if role.is_some() {
                        *store_counts.entry(candidate).or_default() += 1;
                    }
                }
            }
        }
        let cells: Vec<_> = cells
            .into_iter()
            .filter_map(|(location, role)| {
                Some(CellRole {
                    location,
                    role: role?,
                    stores: store_counts.get(&location).copied().unwrap_or(0),
                })
            })
            .collect();
        let known: BTreeMap<_, _> = cells
            .iter()
            .map(|cell| (cell.location, cell.role))
            .collect();
        let mut registers = BTreeMap::<usize, Option<ValueRole>>::new();
        let initial = initial_dependencies(&function, &mut work)?;
        let mut resolver = Resolver::new(&index, Some(&known), &mut work);
        for block in &function.ssa().blocks {
            for point in &block.points {
                resolver.work.spend(point.reads.len() + 1)?;
                for read in &point.reads {
                    if initial.contains(&read.value) {
                        registers.insert(read.register.0, None);
                    }
                }
                let Some(version) = point.definition else {
                    continue;
                };
                let ssa::Definition::Assignment { register, .. } =
                    function.ssa().values.get(version.0)?
                else {
                    return None;
                };
                let role = match resolver.resolve(Key::Ssa(version), 0)? {
                    Hint::Role(role) => Some(role),
                    _ => None,
                };
                let value = registers.entry(register.0).or_insert(role);
                if *value != role {
                    *value = None;
                }
            }
        }
        Some(Self {
            source,
            cells,
            unresolved_writes,
            registers: registers
                .into_iter()
                .filter_map(|(r, role)| Some((r, role?)))
                .collect(),
        })
    }
}

fn end(location: StackLocation) -> Option<i64> {
    location.offset.checked_add(location.width.bytes() as i64)
}

// Entry and join phis can forward a value that has never been assigned on one
// incoming path. Stop at real assignments; they have their own purpose recipe.
fn initial_dependencies(function: &Function, work: &mut Work) -> Option<BTreeSet<ssa::ValueId>> {
    let mut reverse = vec![Vec::new(); function.ssa().values.len()];
    let mut initial = BTreeSet::new();
    let mut pending = VecDeque::new();
    for (index, value) in function.ssa().values.iter().enumerate() {
        work.spend(1)?;
        let id = ssa::ValueId(index);
        match value {
            ssa::Definition::Initial { .. } => {
                initial.insert(id);
                pending.push_back(id);
            }
            ssa::Definition::Phi { inputs, .. } => {
                work.spend(inputs.len())?;
                for input in inputs {
                    reverse.get_mut(input.value.0)?.push(id);
                }
            }
            _ => {}
        }
    }
    while let Some(source) = pending.pop_front() {
        work.spend(reverse[source.0].len() + 1)?;
        for &target in &reverse[source.0] {
            if initial.insert(target) {
                pending.push_back(target);
            }
        }
    }
    Some(initial)
}

struct Work(usize);
impl Work {
    fn spend(&mut self, count: usize) -> Option<()> {
        self.0 = self.0.checked_sub(count)?;
        Some(())
    }
}
