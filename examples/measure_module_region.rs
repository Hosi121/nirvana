//! Compare the physical extent of entry projections, even when C generation
//! times out. Known CFG edges give a static upper bound on visited sites.
//! The original module can reach more code after the first region exit.
use nirvana::codegen::module_region;
use nirvana::ir::Control;
use nirvana::module_ir::{self, Instruction};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufWriter, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1).collect::<Vec<_>>();
    let with_lines = args.len() == 3 && args[2] == "--result-lines";
    if with_lines {
        args.pop();
    }
    let [elf, symbol]: [String; 2] = args
        .try_into()
        .map_err(|_| "usage: measure_module_region ELF SYMBOL [--result-lines]")?;
    let bytes = std::fs::read(elf)?;
    let options = nirvana::linked_elf::LinkedOptions::for_elf(&bytes);
    let module = module_ir::lift_elf(&bytes, &symbol, options)?;
    let src = &module.program;
    let root = src
        .functions()
        .iter()
        .find(|f| f.address == src.entry())
        .ok_or("missing entry")?;
    let bounds = root.address
        ..root
            .address
            .checked_add(root.size)
            .ok_or("entry overflow")?;
    let region = module_region::recover(&module)?;
    let cfg = region.program().cfg();
    let mut reached = BTreeSet::new();
    for block in cfg.reachable_blocks() {
        for site in &cfg.instructions()[cfg.block(block).instructions.clone()] {
            if !bounds.contains(&site.address) {
                continue; // Synthetic guards and conditional exits have no source bytes.
            }
            let run = region
                .runs()
                .get(&site.address)
                .map_or(std::slice::from_ref(&site.address), Vec::as_slice);
            for &pc in run {
                if !reached.insert(pc) {
                    return Err("duplicate source instruction".into());
                }
            }
        }
    }
    let mut out = BufWriter::new(std::io::stdout().lock());
    writeln!(out, "# {}", nirvana::BUILD_VERSION)?;
    writeln!(out, "pc\tbytes\tinstruction\tprojection")?;
    for i in src
        .instructions()
        .iter()
        .filter(|i| bounds.contains(&i.address()))
    {
        let pc = i.address();
        let kind = match i {
            Instruction::Core(_) => "scalar",
            Instruction::Vector(v) if v.memory.is_some() => "vector-memory",
            Instruction::Vector(_) => "vector-register",
            Instruction::StoreString { .. } | Instruction::MoveString { .. } => "string",
            Instruction::Transfer { link: Some(_), .. } => "call",
            Instruction::Transfer { .. } | Instruction::ConditionalTransfer { .. } => "transfer",
            Instruction::Return { .. } => "return",
            Instruction::Divide { .. } => "divide",
            Instruction::InvalidOpcode { .. } => "invalid",
        };
        let status = if !reached.remove(&pc) {
            "outside"
        } else if region.boundaries().contains_key(&pc) {
            "stop-before"
        } else {
            "included"
        };
        writeln!(out, "{pc:#x}\t{}\t{kind}\t{status}", i.size())?;
    }
    if !reached.is_empty() {
        return Err("unknown physical site in region".into());
    }
    if with_lines {
        result_lines(&mut out, &region, bounds)?;
    }
    out.flush()?;
    Ok(())
}

/// Each row has three fields before the original line, which may contain
/// tabs. Synthetic guards point back to the transfer that introduced them.
fn result_lines(
    out: &mut impl Write,
    region: &module_region::Region,
    root: std::ops::Range<u64>,
) -> Result<(), Box<dyn std::error::Error>> {
    let (rendered, lines) = region.emit_result_with_sites()?;
    let mut owners = BTreeMap::new();
    for step in region.program().instructions() {
        if !root.contains(&step.address) {
            continue;
        }
        match step.control {
            Control::Jump(first) if region.guards().contains_key(&step.address) => {
                for i in 0..=region.guards()[&step.address].len() {
                    owners.insert(first + i as u64, step.address);
                }
            }
            Control::Branch { target, .. } if !root.contains(&target) => {
                owners.insert(target, step.address);
            }
            _ => {}
        }
    }
    writeln!(out, "line\tkind\tpcs\tcode")?;
    for (i, text) in rendered.code.lines().enumerate() {
        let n = i + 1;
        let mut pcs = BTreeSet::new();
        let mut synthetic = false;
        let mut packed = false;
        for &site in lines.get(&n).into_iter().flatten() {
            if let Some(&pc) = owners.get(&site) {
                synthetic = true;
                pcs.insert(pc);
            } else if let Some(run) = region.runs().get(&site) {
                packed = true;
                pcs.extend(run);
            } else if root.contains(&site) {
                pcs.insert(site);
            } else {
                return Err(format!("unresolved projected address {site:#x}").into());
            }
        }
        let kind = if pcs.is_empty() {
            "-"
        } else if packed {
            "run"
        } else if synthetic {
            "transfer"
        } else if pcs.len() > 1 {
            "group"
        } else {
            "site"
        };
        let pcs = pcs
            .iter()
            .map(|pc| format!("{pc:#x}"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(out, "{n}\t{kind}\t{pcs}\t{text}")?;
    }
    Ok(())
}
