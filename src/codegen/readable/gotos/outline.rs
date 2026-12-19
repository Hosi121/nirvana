//! Share repeated single-byte refills across checked pre-test loops.
//! Only identical ordered statements are shared. Loop tests and stream
//! reloads have their own proof, independent of the one-byte helper.
use super::*;
use crate::dataflow::allocation::dead_on_entry;
use std::ops::Range;

mod repeat;
#[cfg(test)]
mod tests;

// These are storage identities *after* allocation. Each temporary must
// be dead at the body, back edge and no-input exit. Only buffered_bits
// crosses the call by reference. Guest addresses always stay integers.
const SCRATCH: [(&str, &str); 8] = [
    ("input_remaining", "uint32_t"),
    ("input_cursor", "uint64_t"),
    ("bit_buffer", "uint32_t"),
    ("input_byte", "uint8_t"),
    ("consumed_low_addr", "uint64_t"),
    ("consumed_low", "uint32_t"),
    ("consumed_high_addr", "uint64_t"),
    ("consumed_high", "uint32_t"),
];
const INPUTS: [(&str, &str); 3] = [
    ("state_base", "uint64_t"),
    ("input_stream", "uint64_t"),
    ("buffered_bits", "uint32_t"),
];
const STREAM: &str = "input_stream = read64(state_base);";
const WAIT: &str = "if (input_remaining == 0) goto ";

struct Span {
    header: BlockId,
    first: BlockId,
    text: Range<usize>,
}

#[derive(Default)]
pub(super) struct Bodies {
    open: Option<Span>,
    closed: Vec<Span>,
}

impl Bodies {
    pub fn start(&mut self, header: BlockId, next: &[Event], offset: usize) {
        self.open = match next {
            [Event::Block(id), Event::Block(first), ..] if *id == header => Some(Span {
                header,
                first: *first,
                text: offset..offset,
            }),
            _ => None,
        };
    }

    pub fn end(&mut self, id: BlockId, offset: usize) {
        if let Some(mut span) = self.open.take()
            && id == span.header
            && self.closed.len() < 64
            && offset - span.text.start <= 4096
        {
            span.text.end = offset;
            self.closed.push(span);
        }
    }

    pub fn share(
        &self,
        printer: &Printer<'_>,
        code: &str,
        names: &Labels,
        switch: Option<&table::Switch>,
        lines: &mut sites::Sites,
    ) -> Option<String> {
        if self.closed.len() < 2
            || !printer.compact_memory
            || !printer.region
            || code.len() > c_tokens::MAX_BYTES
        {
            return None;
        }
        let mut slots = BTreeMap::new();
        for (index, (name, ty)) in SCRATCH.iter().chain(&INPUTS).enumerate() {
            let mut found = false;
            for (&id, actual) in &printer.names {
                if actual != name {
                    continue;
                }
                if printer.local_type(Reg(id)) != *ty {
                    return None;
                }
                if index < SCRATCH.len() {
                    slots.insert(id, index);
                }
                found = true;
            }
            if !found {
                return None;
            }
        }
        let dead = dead_on_entry(printer.source_program, &slots)?;
        let proof = repeat::Proof::collect(printer, names, switch);
        self.replace_tracked(code, &dead, names, proof.as_ref(), lines)
    }

    #[cfg(test)]
    fn replace(
        &self,
        code: &str,
        dead: &BTreeSet<BlockId>,
        names: &Labels,
        proof: Option<&repeat::Proof>,
    ) -> Option<String> {
        self.replace_tracked(code, dead, names, proof, &mut sites::Sites::default())
    }

    fn replace_tracked(
        &self,
        code: &str,
        dead: &BTreeSet<BlockId>,
        names: &Labels,
        proof: Option<&repeat::Proof>,
        lines: &mut sites::Sites,
    ) -> Option<String> {
        let labels = dead
            .iter()
            .map(|&id| names.name(id))
            .collect::<BTreeSet<_>>();
        let mut groups = BTreeMap::<String, Vec<(&Span, Site)>>::new();
        for span in &self.closed {
            if dead.contains(&span.header)
                && dead.contains(&span.first)
                && let Some((body, site)) = site(code, span.text.clone(), &labels)
            {
                groups.entry(body).or_default().push((span, site));
            }
        }
        let (body, sites) = groups.into_iter().max_by_key(|(_, sites)| sites.len())?;
        if sites.len() < 2 || code.contains("refill_byte") {
            return None;
        }
        let start = code[..code.find(" nirvana_readable(")?].rfind('\n')? + 1;
        let mut result = String::with_capacity(code.len());
        result.push_str(&code[..start]);
        result.push_str("static inline int refill_byte(struct nirvana_memory m, uint64_t state_base,\n                               uint64_t input_stream, uint32_t *bit_count) {\n");
        result.push_str(&body);
        result.push_str("    *bit_count = buffered_bits;\n    return 1;\n}\n\n");
        let mut calls: Vec<_> = sites
            .iter()
            .map(|(_, site)| Replacement {
                range: site.range.clone(),
                text: format!(
                    "{}if (!refill_byte(m, state_base, input_stream, &buffered_bits)) goto {};\n",
                    site.indent, site.exit
                ),
            })
            .collect();
        if proof.is_some_and(|proof| proof.replace(code, &sites, &mut calls)) {
            result.push_str(repeat::HELPER);
        }
        let mut caller = String::new();
        let mut offset = start;
        for call in &calls {
            caller.push_str(code.get(offset..call.range.start)?);
            caller.push_str(&call.text);
            offset = call.range.end;
        }
        caller.push_str(code.get(offset..)?);
        // Omit a caller declaration only if nothing else refers to it.
        let tokens = c_tokens::tokens(&caller)?;
        let mut unused = SCRATCH
            .iter()
            .filter(|(name, _)| tokens.iter().filter(|t| t.text(&caller) == *name).count() == 1)
            .map(|(name, ty)| format!("    {ty} {name};\n"))
            .collect::<BTreeSet<_>>();
        // If the last explicit reference became a switch break, omit only
        // the unused label. Keep the common continuation in place.
        if let Some(proof) = proof {
            for name in proof.after_loops.values().collect::<BTreeSet<_>>() {
                if tokens.iter().filter(|t| t.text(&caller) == name).count() == 1 {
                    unused.insert(format!("{name}:;\n"));
                }
            }
        }
        let mut removed = Vec::new();
        let mut offset = 0;
        for line in caller.split_inclusive('\n') {
            if !unused.remove(line) {
                result.push_str(line);
            } else {
                removed.push((offset..offset + line.len(), false));
            }
            offset += line.len();
        }
        if !unused.is_empty() || result.len() >= code.len() {
            return None;
        }
        if !lines.0.is_empty() {
            lines.rewrite(code, calls.into_iter().map(|c| (c.range, true)));
            // Only the caller can contain anchors. Rebase it before dropping
            // dead declarations and labels, then add the complete new prelude.
            let prefix = code[..start].lines().count();
            let mut relative = sites::Sites(
                std::mem::take(&mut lines.0)
                    .into_iter()
                    .map(|(n, v)| (n - prefix, v))
                    .collect(),
            );
            let kept = caller.lines().count() - removed.len();
            relative.rewrite(&caller, removed);
            relative.prepend(result.lines().count() - kept);
            *lines = relative;
        }
        Some(result)
    }
}

struct Replacement {
    range: Range<usize>,
    text: String,
}

struct Site {
    range: Range<usize>,
    indent: String,
    exit: String,
}

fn site(code: &str, mut range: Range<usize>, exits: &BTreeSet<String>) -> Option<(String, Site)> {
    let source = code.get(range.clone())?;
    let mut lines = source.lines();
    let mut first = lines.next()?;
    let indent = &first[..first.len() - first.trim_start().len()];
    if first.trim() == STREAM {
        range.start += first.len() + 1;
        first = lines.next()?;
    }
    let load = first.strip_prefix(indent)?;
    if !load.starts_with("input_remaining = read32(input_stream + ") || !load.ends_with(");") {
        return None;
    }
    let exit = lines
        .next()?
        .strip_prefix(indent)?
        .strip_prefix(WAIT)?
        .strip_suffix(';')?;
    if !exits.contains(exit) {
        return None;
    }
    let mut body = format!(
        "    uint32_t {load}\n    if (input_remaining == 0) return 0;\n    uint32_t buffered_bits = *bit_count;\n"
    );
    let mut declared = BTreeSet::from(["input_remaining"]);
    let mut carry = false;
    let mut increment = false;
    for line in lines {
        let text = line.strip_prefix(indent)?;
        if text == "if (consumed_low == 0) {" && !carry {
            carry = true;
        } else if text == "}" && carry {
            carry = false;
        } else if text == "buffered_bits += 8u;" && !carry && !increment {
            increment = true;
        } else {
            let s = text.trim_start();
            if !s.ends_with(';') {
                return None;
            }
            if let Some((name, _)) = s.split_once(" = ") {
                let (_, ty) = SCRATCH.iter().find(|(n, _)| *n == name)?;
                if !declared.insert(name) {
                    return None;
                }
                line_with_type(&mut body, text, ty);
                continue;
            }
            if !(s.starts_with("write32(") || s.starts_with("write64(")) {
                return None;
            }
        }
        writeln!(body, "    {text}").unwrap();
    }
    if carry || !increment || declared.len() != SCRATCH.len() || !closed(&body) {
        return None;
    }
    Some((
        body,
        Site {
            range,
            indent: indent.into(),
            exit: exit.into(),
        },
    ))
}

fn line_with_type(body: &mut String, text: &str, ty: &str) {
    let s = text.trim_start();
    writeln!(body, "    {}{ty} {s}", &text[..text.len() - s.len()]).unwrap();
}

// No unseen locals, control transfers or calls may enter the helper.
// This is a closed subset of the printer's own vocabulary.
fn closed(text: &str) -> bool {
    c_tokens::tokens(text).is_some_and(|tokens| {
        tokens.into_iter().filter(|t| t.identifier).all(|t| {
            let name = t.text(text);
            matches!(
                name,
                "uint8_t"
                    | "uint32_t"
                    | "uint64_t"
                    | "UINT64_C"
                    | "if"
                    | "return"
                    | "bit_count"
                    | "read8"
                    | "read32"
                    | "read64"
                    | "write32"
                    | "write64"
            ) || SCRATCH.iter().chain(&INPUTS).any(|(n, _)| *n == name)
        })
    })
}
