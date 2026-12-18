//! Readable placement is selected independently of expanded core recovery.
//! Every accepted layout retains the original correspondence and copy bounds.

use crate::control_flow::structure::{StructureError, StructuredFunction};
use crate::model::ir::Program;

pub(super) fn recover(program: &Program) -> Result<StructuredFunction, StructureError> {
    StructuredFunction::recover_for_readable(program)
}

/// Only an irreducible CFG is reusable. Even then, the next candidate
/// might fit the bounded multiple-entry splitter. Never reuse a tree,
/// a successful correspondence or a failure that depends on expressions.
#[derive(Clone, Copy, Default)]
pub(super) struct Retry<'a>(Option<&'a crate::control_flow::cfg::Cfg>);

impl<'a> Retry<'a> {
    pub fn after(source: &'a Program, result: &Result<StructuredFunction, StructureError>) -> Self {
        Self(matches!(result, Err(StructureError::Irreducible)).then_some(source.cfg()))
    }

    fn unchanged_and_too_large(self, program: &Program) -> bool {
        self.0.is_some_and(|cfg| {
            let next = program.cfg();
            cfg.entry() == next.entry()
                && cfg.instructions() == next.instructions()
                && cfg.blocks() == next.blocks()
                && !StructureError::Irreducible.can_retry_with_more_copies(program)
        })
    }

    pub fn recover(self, program: &Program) -> Result<StructuredFunction, StructureError> {
        if self.unchanged_and_too_large(program) {
            return Err(StructureError::Irreducible);
        }
        recover(program)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ir::{Control, Expr, IrInstruction, Reg};

    fn graph(count: usize, edge: u64) -> Program {
        let branch = |n, pc| Control::Branch {
            condition: Expr::Register(Reg(n)),
            target: pc,
        };
        let code = [
            branch(0, edge),
            Control::Jump(2),
            branch(1, 1),
            Control::Return(Expr::Const(1)),
        ];
        Program::new(
            0,
            count,
            code.into_iter()
                .enumerate()
                .map(|(i, control)| IrInstruction {
                    address: i as u64,
                    size: 1,
                    assignments: vec![],
                    control,
                })
                .collect(),
        )
        .unwrap()
    }
    #[test]
    fn retry_when_an_edge_changes_or_the_new_input_fits_the_splitter() {
        let first = graph(4097, 2);
        let result = recover(&first);
        assert!(matches!(result, Err(StructureError::Irreducible)));
        let next = Retry::after(&first, &result);
        assert!(next.unchanged_and_too_large(&graph(4098, 2)));
        assert!(!next.unchanged_and_too_large(&graph(4097, 3)));
        assert!(next.recover(&graph(4097, 3)).is_ok());
        let small = graph(2, 2);
        assert!(!next.unchanged_and_too_large(&small));
        assert_eq!(next.recover(&small).is_ok(), recover(&small).is_ok());
    }
}
