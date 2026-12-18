//! A reload inside the loop must happen on *every* iteration. Passing
//! the last stream pointer here instead could change aliased guest reads.
use super::*;

pub(super) const HELPER: &str =
    "static inline int ensure_bits(struct nirvana_memory m, uint64_t state_base,
                              uint32_t *bit_count, uint32_t required) {
    while (nirvana_signed32(*bit_count) < nirvana_signed32(required)) {
        uint64_t input_stream = read64(state_base);
        if (!refill_byte(m, state_base, input_stream, bit_count)) return 0;
    }
    return 1;
}

";

pub(super) struct Proof {
    pub(super) dead: BTreeSet<BlockId>,
    pub(super) exits: BTreeSet<String>,
    pub(super) dynamic: bool,
    pub(super) after_loops: BTreeMap<BlockId, String>,
}

impl Proof {
    pub(super) fn collect(
        printer: &Printer<'_>,
        labels: &Labels,
        switch: Option<&table::Switch>,
    ) -> Option<Self> {
        let program = printer.source_program;
        // Moving the base into an argument reads it on zero-trip paths.
        // Its copy from the initial immutable state parameter must dominate
        // every loop. The header itself has no assignments.
        let entry = program.cfg().block(program.cfg().entry());
        let name = |r: Reg| printer.names.get(&r.0).map(String::as_str);
        if !program.instructions()[entry.instructions.clone()]
            .iter()
            .flat_map(|i| &i.assignments)
            .any(|a| {
                matches!((&a.destination, &a.value),
                (Place::Register(d), Expr::Register(s)) if name(*d) == Some("state_base")
                    && name(*s) == Some("bit_state"))
            })
        {
            return None;
        }
        let mut stream = BTreeMap::new();
        let mut width = None;
        for (&id, name) in &printer.names {
            match name.as_str() {
                "input_stream" => {
                    stream.insert(id, 0);
                }
                "bit_width" => {
                    width =
                        Some(width.unwrap_or(true) && printer.local_type(Reg(id)) == "uint32_t");
                }
                _ => {}
            }
        }
        // The original reload overwrites the slot first. It must be dead
        // both after the back edge (including the normal loop exit) and
        // after an early exit. Otherwise keep the caller's own loop.
        let dead = dead_on_entry(program, &stream)?;
        let exits = dead.iter().map(|&id| labels.name(id)).collect();
        Some(Self {
            dead,
            exits,
            dynamic: width == Some(true),
            after_loops: switch
                .into_iter()
                .flat_map(|s| &s.after_loops)
                .map(|(&header, &dst)| (header, labels.name(dst)))
                .collect(),
        })
    }

    fn required(&self, header: &str) -> Option<String> {
        if self.dynamic
            && header == "while (nirvana_signed32(bit_width) > nirvana_signed32(buffered_bits)) {"
        {
            return Some("bit_width".into());
        }
        let literal = header
            .strip_prefix("while (nirvana_signed32(buffered_bits) <= ")?
            .strip_suffix(") {")?;
        let last: u32 = literal.parse().ok()?;
        // Only canonical nonnegative literals. Increment without signed
        // overflow and preserve a signed comparison even for negative counts.
        (last < 32 && literal == last.to_string()).then(|| (last + 1).to_string())
    }

    fn replacement(&self, code: &str, span: &Span, site: &Site) -> Option<Replacement> {
        if span.text.start == site.range.start
            || !self.dead.contains(&span.header)
            || !self.exits.contains(&site.exit)
        {
            return None;
        }
        let indent = site.indent.strip_suffix("    ")?;
        let header = code.get(..span.text.start)?.lines().next_back()?;
        let required = self.required(header.strip_prefix(indent)?)?;
        let close = format!("{indent}}}\n");
        if !code.get(span.text.end..)?.starts_with(&close) {
            return None;
        }
        let start = span.text.start.checked_sub(header.len() + 1)?;
        // A break is possible only now that the entire inner loop will
        // disappear. A different successor or a nested loop keeps its goto.
        let wait = if self.after_loops.get(&span.header) == Some(&site.exit) {
            "break".to_owned()
        } else {
            format!("goto {}", site.exit)
        };
        Some(Replacement {
            range: start..span.text.end + close.len(),
            text: format!(
                "{indent}if (!ensure_bits(m, state_base, &buffered_bits, {required})) {wait};\n"
            ),
        })
    }

    pub(super) fn replace(
        &self,
        code: &str,
        sites: &[(&Span, Site)],
        calls: &mut [Replacement],
    ) -> bool {
        if code.contains("ensure_bits") {
            return false;
        }
        let mut shorter = Vec::new();
        let mut saved = 0;
        for (i, (span, site)) in sites.iter().enumerate() {
            let Some(candidate) = self.replacement(code, span, site) else {
                continue;
            };
            let direct = &calls[i];
            let before = candidate.range.len() - direct.range.len() + direct.text.len();
            if before > candidate.text.len() {
                saved += before - candidate.text.len();
                shorter.push((i, candidate));
            }
        }
        // Keep a direct caller so the stream local is still used even when
        // there was a separate initial load outside all refill bodies.
        if saved <= HELPER.len() || shorter.len() == sites.len() {
            return false;
        }
        for (i, call) in shorter {
            calls[i] = call;
        }
        true
    }
}
