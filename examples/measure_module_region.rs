//! Compare the physical extent of entry projections, even when C generation
//! times out. Known CFG edges give a static upper bound on visited sites.
//! The original module can reach more code after the first region exit.
use nirvana::codegen::module_region;
use nirvana::module_ir::{self, Instruction};
use std::collections::BTreeSet;
use std::io::{BufWriter, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let [elf, symbol]: [String; 2] = std::env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: measure_module_region ELF SYMBOL")?;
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
    out.flush()?;
    Ok(())
}
