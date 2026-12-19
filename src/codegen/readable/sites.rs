//! Line anchors for the selected exit-PC/RAX rendering. An anchor identifies
//! the projected statement that was printed, not every producer of its inputs.
//! Keep this side channel out of layout costs and the C text itself.

use std::collections::BTreeMap;
use std::ops::Range;

#[derive(Default, Debug, Clone)]
pub(crate) struct Sites(pub BTreeMap<usize, Vec<u64>>);

/// Boundaries are recorded at line starts. A new boundary closes the old
/// span, including when an early continue omits a fall-through transfer.
#[derive(Default)]
pub(super) struct Marks {
    enabled: bool,
    starts: Vec<(usize, Vec<u64>)>,
}

impl Marks {
    pub fn new(enabled: bool) -> Self {
        Self {
            enabled,
            ..Self::default()
        }
    }

    pub fn set(&mut self, code: &str, sites: impl IntoIterator<Item = u64>) {
        if !self.enabled {
            return;
        }
        debug_assert!(code.is_empty() || code.ends_with('\n'));
        if self
            .starts
            .last()
            .is_some_and(|(offset, _)| *offset == code.len())
        {
            self.starts.pop();
        }
        self.starts.push((code.len(), sites.into_iter().collect()));
    }

    pub fn finish(self, code: &str) -> Sites {
        let mut result = Sites::default();
        if self.starts.is_empty() {
            return result;
        }
        let mut starts = self.starts.into_iter().peekable();
        let mut pcs = Vec::new();
        let mut offset = 0;
        for (index, text) in code.split_inclusive('\n').enumerate() {
            if starts.peek().is_some_and(|(start, _)| *start == offset) {
                pcs = starts.next().unwrap().1;
            }
            if !pcs.is_empty() && !matches!(text.trim(), "" | "{" | "}") {
                result.0.insert(index + 1, pcs.clone());
            }
            offset += text.len();
        }
        result
    }
}

impl Sites {
    pub fn prepend(&mut self, count: usize) {
        if !self.0.is_empty() && count != 0 {
            self.0 = std::mem::take(&mut self.0)
                .into_iter()
                .map(|(line, sites)| (line + count, sites))
                .collect();
        }
    }

    /// Ordered whole-line deletions and replacements. For an outlined call
    /// keep the union of the sites in that particular copy, never the sites
    /// from the first copy found or from a discarded candidate.
    pub fn rewrite(&mut self, code: &str, edits: impl IntoIterator<Item = (Range<usize>, bool)>) {
        if self.0.is_empty() {
            return;
        }
        let mut sites = std::mem::take(&mut self.0);
        let mut edits = edits.into_iter().peekable();
        let mut offset = 0;
        let mut dest = 0;
        for (index, text) in code.split_inclusive('\n').enumerate() {
            while edits.peek().is_some_and(|(range, _)| range.end <= offset) {
                edits.next();
            }
            let edit = edits.peek().filter(|(r, _)| r.contains(&offset));
            if edit.is_none_or(|(r, _)| r.start == offset) && !matches!(edit, Some((_, false))) {
                dest += 1;
            }
            if !matches!(edit, Some((_, false)))
                && let Some(pcs) = sites.remove(&(index + 1))
            {
                self.0.entry(dest).or_default().extend(pcs);
            }
            offset += text.len();
        }
        for pcs in self.0.values_mut() {
            pcs.sort_unstable();
            pcs.dedup();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_lines_and_unused_steps_do_not_borrow_the_previous_pc() {
        let mut marks = Marks::new(true);
        let mut code = String::from("f() {\n");
        marks.set(&code, [7]);
        marks.set(&code, [8, 9]);
        code.push_str("if (test) {\n");
        marks.set(&code, [10]);
        code.push_str("work();\n}\n");
        marks.set(&code, []);
        code.push_str("join:;\n");
        marks.set(&code, [11]);
        code.push_str("ret();\n}\n");
        let mut sites = marks.finish(&code);
        assert_eq!(
            sites.0,
            BTreeMap::from([(2, vec![8, 9]), (3, vec![10]), (6, vec![11])])
        );
        let join = code.find("join").unwrap();
        sites.rewrite(&code, [(6..join, true), (join..join + 7, false)]);
        sites.prepend(2);
        assert_eq!(
            sites.0,
            BTreeMap::from([(4, vec![8, 9, 10]), (5, vec![11])])
        );
    }
}
