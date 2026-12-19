//! Entry-only projection for reading module regions. The observable
//! result is the exit PC and guest memory, optionally also RAX before RET. This is not a resumable frame.
//! Each indirect transfer evaluates the original target once, then dispatches
//! by that value. Hints only choose which continuations we try to inline.
use crate::codegen::module_tail_dispatch::MAX_CASES_PER_TRANSFER;
use crate::codegen::readable::{ReadableC, emit_region};
use crate::model::ir::{Assignment, BinaryOp, Control, Expr, IrInstruction, Program, Reg};
use crate::model::module_ir::{Instruction, Module, Target};
use std::collections::{BTreeMap, BTreeSet};

mod compact;
mod initial;
pub(super) use initial::InitialTable;
mod slot;

const MAX_REGION_STEPS: usize = 2048;
const MAX_SITES: usize = 4096;

pub type StatementSites = BTreeMap<usize, Vec<u64>>;

#[derive(Debug)]
pub struct Region {
    program: Program,
    initial: Option<InitialTable>,
    /// Projected steps covering several sequential machine instructions.
    runs: BTreeMap<u64, Vec<u64>>,
    /// Source branch -> local target PCs in comparison order.
    guards: BTreeMap<u64, Vec<u64>>,
    /// Exit before executing these instructions (including RET).
    boundaries: BTreeMap<u64, &'static str>,
    returns: BTreeSet<u64>,
    // Table address, computed PC -> initial-image indices (display only).
    slots: BTreeMap<(u64, u64), Vec<u64>>,
    /// Branch selecting the entry in the initial image, outside this view.
    dispatch: Option<u64>,
    /// Display-only consequences after a subset of shared exits.
    continuations: Vec<String>,
}

impl Region {
    pub fn program(&self) -> &Program {
        &self.program
    }
    /// Each key is the first PC of a straight run. All other physical
    /// sites in the projected program still denote single instructions.
    pub fn runs(&self) -> &BTreeMap<u64, Vec<u64>> {
        &self.runs
    }
    pub fn guards(&self) -> &BTreeMap<u64, Vec<u64>> {
        &self.guards
    }
    pub fn boundaries(&self) -> &BTreeMap<u64, &'static str> {
        &self.boundaries
    }
    pub fn emit(&self) -> Result<ReadableC, String> {
        let rendered = emit_region(&self.program, None, self.initial.as_ref(), false)
            .map_err(|e| e.to_string())?;
        Ok(self.describe(rendered, "Result = exit PC, not the function result."))
    }

    /// Observe RAX at RET as well as the stopping PC. Keep the distinction
    /// between reaching a RET and computing its address as an unknown target.
    pub fn emit_result(&self) -> Result<ReadableC, String> {
        self.render_result(false)
    }

    /// Also return 1-based C lines mapped to projected instruction addresses.
    /// These are statement anchors after reduction, not def-use provenance.
    /// Resolve packed steps via runs(). Synthetic guards have no source bytes.
    pub fn emit_result_with_sites(&self) -> Result<(ReadableC, StatementSites), String> {
        let mut rendered = self.render_result(true)?;
        let sites = std::mem::take(&mut rendered.result_sites.0);
        Ok((rendered, sites))
    }

    fn render_result(&self, locations: bool) -> Result<ReadableC, String> {
        let mut code = self.program.instructions().to_vec();
        for i in &mut code {
            if self.returns.contains(&i.address) {
                i.control = Control::Return(Expr::Register(Reg(crate::x86::RAX)));
            }
        }
        let cfg = self.program.cfg();
        let projected = Program::new(
            cfg.block(cfg.entry()).start,
            self.program.register_count(),
            code,
        )
        .map_err(|e| e.to_string())?;
        let rendered = emit_region(
            &projected,
            Some(&self.returns),
            self.initial.as_ref(),
            locations,
        )
        .map_err(|e| e.to_string())?;
        Ok(self.describe(
            rendered,
            "Result = exit PC and, only when returned is set, RAX before RET.",
        ))
    }

    fn describe(&self, mut rendered: ReadableC, result: &str) -> ReadableC {
        let mut header = format!(
            "/* Entry-only region. {result}\n   Observes RAM; no register writeback or PC resumption.\n"
        );
        if !self.runs.is_empty() {
            let count: usize = self.runs.values().map(Vec::len).sum();
            header.push_str(&format!("   {count} straight-line instructions in {} ordered runs. No intermediate PC observations.\n",self.runs.len()));
        }
        if let Some(pc) = self.dispatch {
            let cfg = self.program.cfg();
            let entry = cfg.block(cfg.entry()).start;
            header.push_str(&format!(
                "   Start at {entry:#x} with live inputs after dispatch at {pc:#x}. The dispatcher is outside this region.\n"
            ));
        }
        for (exit, kind) in &self.boundaries {
            header.push_str(&format!("   Stop before {kind} at {exit:#x} ({exit}).\n"));
        }
        if !self.continuations.is_empty() {
            header.push_str(
                "   The following paths are outside this region and assume successful accesses.\n",
            );
            for action in &self.continuations {
                header.push_str(&format!("   {action}\n"));
            }
        }
        for ((base, target), indices) in &self.slots {
            header.push_str(&format!(
                "   Initial table {base}, slots {indices:?} -> {target:#x} ({target}).\n"
            ));
        }
        header.push_str("   Other exits retain the actual transfer target. */\n");
        rendered.result_sites.prepend(header.matches('\n').count());
        rendered.code.insert_str(0, &header);
        rendered
    }
}

pub fn recover(module: &Module) -> Result<Region, String> {
    recover_inner(module, None)
}

/// Start at the destination of a zero-based initial table slot. The caller
/// supplies values at that PC. Shared continuations remain explicit exits.
pub fn recover_slot(module: &Module, index: u64) -> Result<Region, String> {
    recover_inner(module, Some(index))
}

fn recover_inner(module: &Module, index: Option<u64>) -> Result<Region, String> {
    let src = &module.program;
    if src.memory_layout().is_some() {
        return Err("region requires contiguous guest RAM".into());
    }
    let entry = src.entry();
    let root = src
        .functions()
        .iter()
        .find(|f| f.address == entry)
        .ok_or("missing entry region")?;
    let end = entry.checked_add(root.size).ok_or("region overflow")?;
    let owns = |pc: &u64| (entry..end).contains(pc);
    let mut body: BTreeMap<_, _> = src
        .instructions()
        .iter()
        .filter(|i| owns(&i.address()))
        .map(|i| (i.address(), i))
        .collect();
    if module.jump_tables.len() > 8192 {
        return Err("region table count limit".into());
    }
    let mut slots = BTreeMap::<(u64, u64), Vec<u64>>::new();
    let mut boundaries = BTreeMap::new();
    let mut dispatch = None;
    let entry = if let Some(index) = index {
        let selection = slot::select(module, &mut body, index)?;
        dispatch = Some(selection.branch);
        slots.insert((selection.table, selection.entry), vec![index]);
        for pc in selection.shared {
            if !matches!(body[&pc], Instruction::Return { .. }) {
                boundaries.insert(pc, "shared continuation");
            }
        }
        selection.entry
    } else {
        entry
    };
    // The ordinary projection keeps one site per instruction. For a
    // larger entry, bound the raw site count separately and check the
    // exact ordered effects of any merged straight runs before emission.
    let compact = dispatch.is_none() && body.len() > MAX_REGION_STEPS;
    if body.len() > MAX_SITES || !compact && body.len() > MAX_REGION_STEPS {
        return Err("region source instruction limit".into());
    }
    let mut hints = BTreeMap::<u64, BTreeSet<u64>>::new();
    let mut table_count = 0;
    for table in &module.jump_tables {
        if dispatch.is_some() || !body.contains_key(&table.branch) {
            continue;
        }
        table_count += 1;
        if table_count > 16 {
            return Err("region table count limit".into());
        }
        if table.entries.len() > crate::jump_tables::MAX_ENTRIES {
            return Err("region table entry limit".into());
        }
        let targets = hints.entry(table.branch).or_default();
        for e in &table.entries {
            if targets.len() >= MAX_CASES_PER_TRANSFER {
                break;
            }
            if body.contains_key(&e.target) {
                targets.insert(e.target);
            }
        }
    }

    // Allocate synthetic test sites beyond the physical region. They have no
    // guest effect and their addresses never escape as return values.
    let mut next = end;
    let mut code = Vec::new();
    let mut guards = BTreeMap::new();
    let mut returns = BTreeSet::new();
    let capture = Reg(src.register_count());
    for (&address, &source) in &body {
        if boundaries.contains_key(&address) {
            code.push(site(address, Control::Return(Expr::Const(address))));
            continue;
        }
        let size = source.size();
        let mut assignments = Vec::new();
        let control = match source {
            Instruction::Core(i) => {
                code.push(i.clone());
                continue;
            }
            // Entry projections preserve full-width memory checks in the
            // same instruction, at either size. Slot walks intentionally
            // stop before checked accesses (see slot::direct).
            Instruction::Vector(v) if dispatch.is_none() || slot::register_only(v) => {
                code.push(v.clone().into_checked_core().map_err(|e| e.to_string())?);
                continue;
            }
            Instruction::ConditionalTransfer {
                condition, target, ..
            } => {
                let exit = next;
                next = next.checked_add(1).ok_or("region exit overflow")?;
                code.push(site(exit, Control::Return(Expr::Const(*target))));
                Control::Branch {
                    condition: condition.clone(),
                    target: exit,
                }
            }
            Instruction::Transfer {
                target: Target::Value(target),
                link: None,
                ..
            } => {
                let Some(cases) = hints.remove(&address).filter(|s| !s.is_empty()) else {
                    code.push(IrInstruction {
                        address,
                        size,
                        assignments,
                        control: Control::Return(target.clone()),
                    });
                    continue;
                };
                let start = next;
                let cases: Vec<_> = cases.into_iter().collect();
                next = next
                    .checked_add(cases.len() as u64 + 1)
                    .ok_or("region guard overflow")?;
                assignments.push(Assignment {
                    destination: capture.into(),
                    value: target.clone(),
                });
                for (i, &pc) in cases.iter().enumerate() {
                    let condition =
                        Expr::binary(BinaryOp::Eq, Expr::Register(capture), Expr::Const(pc));
                    code.push(site(
                        start + i as u64,
                        Control::Branch {
                            condition,
                            target: pc,
                        },
                    ));
                }
                code.push(site(next - 1, Control::Return(Expr::Register(capture))));
                guards.insert(address, cases);
                Control::Jump(start)
            }
            _ => {
                let kind = match source {
                    Instruction::Return { .. } => {
                        returns.insert(address);
                        "RET"
                    }
                    Instruction::Transfer { link: Some(_), .. } => "CALL",
                    Instruction::InvalidOpcode { .. } => "UD2",
                    _ => "module effect",
                };
                boundaries.insert(address, kind);
                Control::Return(Expr::Const(address))
            }
        };
        code.push(IrInstruction {
            address,
            size,
            assignments,
            control,
        });
        if code.len() > MAX_SITES {
            return Err("region guard site limit".into());
        }
    }
    if code.len() > MAX_SITES {
        return Err("region guard site limit".into());
    }
    let compact::Packed { code, runs } = compact::project(entry, code, compact)?;
    if compact && code.len() > MAX_REGION_STEPS {
        return Err("region source instruction limit".into());
    }
    let program = Program::new(entry, src.register_count() + 1, code).map_err(|e| e.to_string())?;
    let kept = |pc: &u64| {
        program
            .instructions()
            .binary_search_by_key(pc, |i| i.address)
            .is_ok()
    };
    guards.retain(|pc, _| kept(pc));
    boundaries.retain(|pc, _| kept(pc));
    returns.retain(kept);
    // Describe only the initial tables whose dispatch is still in this
    // region. Slot views already describe their selected external dispatch.
    if dispatch.is_none() {
        for table in &module.jump_tables {
            if !body.contains_key(&table.branch) || !kept(&table.branch) {
                continue;
            }
            let stride = table.width.bytes() as u64;
            for e in &table.entries {
                if let Some(bytes) = e.address.checked_sub(table.table)
                    && bytes % stride == 0
                {
                    slots
                        .entry((table.table, e.target))
                        .or_default()
                        .push(bytes / stride);
                }
            }
        }
    }
    let continuations = if dispatch.is_some() {
        let exits = boundaries
            .iter()
            .filter_map(|(&pc, &kind)| (kind == "shared continuation").then_some(pc))
            .collect();
        super::module_readable::describe_exits(module, root, &exits).unwrap_or_default()
    } else {
        Vec::new()
    };
    let region = Region {
        program,
        initial: InitialTable::read(module, &guards),
        runs,
        guards,
        boundaries,
        returns,
        slots,
        dispatch,
        continuations,
    };
    validate_guards(module, &region)?;
    Ok(region)
}

fn site(address: u64, control: Control) -> IrInstruction {
    IrInstruction {
        address,
        size: 1,
        assignments: vec![],
        control,
    }
}

fn validate_guards(module: &Module, region: &Region) -> Result<(), String> {
    let code = region.program.instructions();
    let at = |pc: u64| {
        code.binary_search_by_key(&pc, |i| i.address)
            .map(|k| &code[k])
            .map_err(|_| "missing guard site")
    };
    let saved = Reg(module.program.register_count());
    for (&pc, cases) in &region.guards {
        let Some(Instruction::Transfer {
            link: None,
            target: Target::Value(target),
            ..
        }) = module
            .program
            .instructions()
            .iter()
            .find(|i| i.address() == pc)
        else {
            return Err("guard source mismatch".into());
        };
        let first = at(pc)?;
        let Control::Jump(mut cursor) = first.control else {
            return Err("missing guard entry".into());
        };
        if !matches!(first.assignments.as_slice(), [a] if a.destination==saved.into() && &a.value==target)
        {
            return Err("guard target evaluation changed".into());
        }
        for &destination in cases {
            let test = at(cursor)?;
            let Control::Branch {
                condition: Expr::Binary(BinaryOp::Eq, a, b),
                target,
            } = &test.control
            else {
                return Err("missing target guard".into());
            };
            if *target != destination
                || **a != Expr::Register(saved)
                || **b != Expr::Const(destination)
                || !test.assignments.is_empty()
            {
                return Err("guard does not match actual target".into());
            }
            cursor = cursor
                .checked_add(u64::from(test.size))
                .ok_or("guard overflow")?;
        }
        let residual = at(cursor)?;
        if residual.control != Control::Return(Expr::Register(saved))
            || !residual.assignments.is_empty()
        {
            return Err("lost residual transfer".into());
        }
    }
    Ok(())
}
