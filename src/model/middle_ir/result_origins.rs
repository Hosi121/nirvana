//! Semantic result definitions in one immutable MIR snapshot.
//!
//! The occurrence and enclosing assignment remain separate from value equality.
//! A destination describes where the expression is used; it supplies no source
//! variable identity, memory equality, ownership or bound on later reloads.
use super::*;
use std::collections::BTreeSet;

const MAX_RESULTS: usize = 4_096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultKind {
    PopulationCount,
    LeadingZeros(Width),
    TrailingZeros(Width),
    UnsignedQuotient,
    SignedQuotient,
    UnsignedRemainder,
    SignedRemainder,
}

impl ResultKind {
    fn of(operation: &Operation) -> Option<Self> {
        Some(match operation {
            Operation::Pure(Pure::Unary(UnaryOp::PopulationCount, _)) => Self::PopulationCount,
            Operation::Pure(Pure::Unary(UnaryOp::CountLeadingZeros(width), _)) => {
                Self::LeadingZeros(*width)
            }
            Operation::Pure(Pure::Unary(UnaryOp::CountTrailingZeros(width), _)) => {
                Self::TrailingZeros(*width)
            }
            Operation::Pure(Pure::Binary(BinaryOp::UDiv, ..)) => Self::UnsignedQuotient,
            Operation::Pure(Pure::Binary(BinaryOp::SDiv, ..)) => Self::SignedQuotient,
            Operation::Pure(Pure::Binary(BinaryOp::URem, ..)) => Self::UnsignedRemainder,
            Operation::Pure(Pure::Binary(BinaryOp::SRem, ..)) => Self::SignedRemainder,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultDestination {
    Register {
        register: Reg,
        version: ssa::ValueId,
    },
    /// RHS value before the store's width truncation. MIR evaluates it after
    /// checking the destination range.
    MemoryValue(Width),
    MemoryAddress,
    Return,
    Branch,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResultOrigin {
    pub kind: ResultKind,
    /// Scoped to `ResultOrigins::function()`; never compare across snapshots.
    pub value: ValueId,
    pub origin: Origin,
    pub destination: ResultDestination,
    /// The operation supplies the enclosing RHS result directly, possibly
    /// through lazy Select arms. False means it is embedded in another value.
    pub direct: bool,
    /// Guarded by a lazy Select arm, independently of CFG reachability.
    pub conditional: bool,
}

/// A complete bounded view of semantic MIR bindings in its actual snapshot.
/// MIR can share equal pure syntax within a region; these are binding records,
/// rather than a count of every original syntactic operator occurrence.
/// Register copies and later memory loads are separate definitions. This first
/// view reports direct and embedded operations without propagating their role
/// through those definitions or choosing a C storage allocation.
#[derive(Debug)]
pub struct ResultOrigins<'a> {
    function: &'a Function,
    records: Vec<ResultOrigin>,
}

impl ResultOrigins<'_> {
    pub fn function(&self) -> &Function {
        self.function
    }
    pub fn records(&self) -> &[ResultOrigin] {
        &self.records
    }
}

impl Function {
    pub fn result_origins(&self) -> Result<ResultOrigins<'_>, Error> {
        let reachable: BTreeSet<_> = self.ssa.blocks.iter().map(|b| b.start).collect();
        let mut work = ssa::Budget::new();
        let mut pending = Vec::new();
        for block in &self.blocks {
            work.spend(1).map_err(Error::Ssa)?;
            if !reachable.contains(&block.address) {
                continue;
            }
            for step in &block.steps {
                work.spend(step.statements.len() + 1).map_err(Error::Ssa)?;
                for statement in &step.statements {
                    match statement {
                        Statement::WriteStorage {
                            storage,
                            version,
                            value,
                        } => {
                            let version = version.ok_or(Error::Invalid("result definition SSA"))?;
                            let register = *self
                                .storages
                                .get(storage.0)
                                .ok_or(Error::Invalid("result destination storage"))?;
                            pending.push((
                                value,
                                ResultDestination::Register { register, version },
                                true,
                                false,
                            ));
                        }
                        Statement::Store {
                            address,
                            width,
                            value,
                        } => {
                            pending.push((address, ResultDestination::MemoryAddress, true, false));
                            pending.push((
                                value,
                                ResultDestination::MemoryValue(*width),
                                true,
                                false,
                            ));
                        }
                    }
                }
            }
            match &block.terminator {
                Terminator::Return(value) => {
                    pending.push((value, ResultDestination::Return, true, false));
                }
                Terminator::Branch { condition, .. } => {
                    pending.push((condition, ResultDestination::Branch, true, false));
                }
                _ => {}
            }
        }
        let mut records = Vec::new();
        while let Some((region, destination, result_path, conditional)) = pending.pop() {
            work.spend(region.bindings.len() + 1).map_err(Error::Ssa)?;
            for binding in &region.bindings {
                let direct = result_path && binding.id == region.result;
                if let Some(kind) = ResultKind::of(&binding.operation) {
                    if records.len() == MAX_RESULTS {
                        return Err(Error::Limit("result origins"));
                    }
                    records.push(ResultOrigin {
                        kind,
                        value: binding.id,
                        origin: binding.origin,
                        destination,
                        direct,
                        conditional,
                    });
                }
                if let Operation::Select {
                    taken, not_taken, ..
                } = &binding.operation
                {
                    pending.push((not_taken, destination, direct, true));
                    pending.push((taken, destination, direct, true));
                }
            }
        }
        work.spend(records.len() * (records.len().checked_ilog2().unwrap_or(0) as usize + 1))
            .map_err(Error::Ssa)?;
        records.sort_by_key(|record| record.value);
        Ok(ResultOrigins {
            function: self,
            records,
        })
    }
}
