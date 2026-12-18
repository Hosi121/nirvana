//! Count outcomes at the original conditional PC. Merely reaching the
//! target (for example through another incoming edge) does not count.
use super::*;
use nirvana::{ir::Control, module_ir::Instruction};

#[derive(Default)]
pub(super) struct Coverage {
    pub(super) visited: BTreeSet<u64>,
    edges: BTreeSet<(u64, u64)>,
    steps: usize,
}

impl Coverage {
    pub(super) fn record(&mut self, report: &module_ir::Report) {
        let stop = matches!(
            report.status,
            Status::Suspended(module_ir::Limit::Instructions)
        )
        .then_some(report.pc);
        self.trace(&report.state.trace, stop);
    }

    fn trace(&mut self, pcs: &[u64], stop: Option<u64>) {
        // A suspended PC can be the last branch's chosen successor, but
        // has not executed. Never join one input to the next.
        self.steps += pcs.len();
        self.visited.extend(pcs);
        let successors = pcs.iter().copied().skip(1).chain(stop);
        self.edges.extend(pcs.iter().copied().zip(successors));
    }

    pub(super) fn check(&self, m: &Module, min_pcs: usize, min_both: usize) {
        let p = &m.program;
        let root = p
            .functions()
            .iter()
            .find(|f| f.address == p.entry())
            .unwrap();
        let range = root.address..root.address + root.size;
        let mut instructions = 0;
        let mut branches = 0;
        let mut both = 0;
        let mut missing = Vec::new();
        let mut unseen = Vec::new();
        for ins in p
            .instructions()
            .iter()
            .filter(|i| range.contains(&i.address()))
        {
            let pc = ins.address();
            instructions += 1;
            if !self.visited.contains(&pc) {
                unseen.push(pc);
            }
            let taken = match ins {
                Instruction::Core(i) => match i.control {
                    Control::Branch { target, .. } => target,
                    _ => continue,
                },
                Instruction::ConditionalTransfer { target, .. } => *target,
                _ => continue,
            };
            let next = pc + u64::from(ins.size());
            // The trace cannot distinguish degenerate branches.
            if taken == next {
                continue;
            }
            branches += 1;
            match (
                self.edges.contains(&(pc, taken)),
                self.edges.contains(&(pc, next)),
            ) {
                (true, true) => both += 1,
                (false, true) => missing.push((pc, taken)),
                (true, false) => missing.push((pc, next)),
                (false, false) => {}
            }
        }
        let visited = instructions - unseen.len();
        eprintln!(
            "{}: {} steps, {visited}/{instructions} entry PCs, both directions {both}/{branches}, one direction {}, first missing edges {:x?}, first unvisited PCs {:x?}",
            root.name,
            self.steps,
            missing.len(),
            &missing[..missing.len().min(16)],
            &unseen[..unseen.len().min(16)]
        );
        assert!(
            visited >= min_pcs,
            "{} lost instruction coverage",
            root.name
        );
        assert!(both >= min_both, "{} lost branch coverage", root.name);
    }
}

#[test]
fn shared_join_and_suspension_are_not_extra_executions() {
    let mut c = Coverage::default();
    c.trace(&[10], Some(11));
    assert_eq!(c.visited, BTreeSet::from([10]));
    assert_eq!(c.edges, BTreeSet::from([(10, 11)]));
    c.trace(&[10], None);
    c.trace(&[20], None);
    c.trace(&[10, 11, 20], None);
    assert!(!c.edges.contains(&(10, 20)));
    c.trace(&[10, 20], None);
    assert!(c.edges.contains(&(10, 20)));
}
