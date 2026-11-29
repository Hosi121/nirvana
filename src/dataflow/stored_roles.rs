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

mod catalog;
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
    /// Exact store sites compatible with this naming purpose.
    pub stores: usize,
    /// Construction round of the naming catalog. Later rounds use only
    /// earlier purposes; this is independent of runtime memory generations.
    pub anchor_round: usize,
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
        let catalog::Catalog {
            cells,
            unresolved_writes,
        } = catalog::Catalog::build(source, &stack, &index, &mut work)?;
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
