//! Bounded lexer for the C subset emitted by this backend.
use std::collections::BTreeSet;
use std::ops::Range;

pub(super) const MAX_BYTES: usize = 16 * 1024 * 1024;
const MAX_TOKENS: usize = 1_000_000;

#[derive(Clone, Copy)]
pub(super) struct Token {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) identifier: bool,
}
impl Token {
    pub(super) fn text(self, code: &str) -> &str {
        &code[self.start..self.end]
    }
}

pub(super) fn tokens(code: &str) -> Option<Vec<Token>> {
    if code.len() > MAX_BYTES
        || code.contains("\\\n")
        || code.contains("\\\r\n")
        || code.contains("??/")
    {
        return None;
    }
    let mut result = Vec::new();
    scan(code, |token| {
        if result.len() == MAX_TOKENS {
            return None;
        }
        result.push(token);
        Some(())
    })?;
    Some(result)
}

// Module bodies can exceed the token-vector budget. Retain only distinct
// helper names; comments, strings, character literals and longer identifiers
// that happen to contain a helper's name must not cause unused definitions.
pub(super) fn helper_calls(code: &str) -> Option<BTreeSet<&str>> {
    let mut calls = BTreeSet::new();
    let mut previous = None;
    scan(code, |token| {
        let text = token.text(code);
        if text == "("
            && let Some(name) = previous
        {
            calls.insert(name);
        }
        previous = (token.identifier && (text.starts_with("nv_") || text.starts_with("nirvana_")))
            .then_some(text);
        Some(())
    })?;
    Some(calls)
}

fn scan(code: &str, mut visit: impl FnMut(Token) -> Option<()>) -> Option<()> {
    let bytes = code.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        let c = bytes[at];
        if c.is_ascii_whitespace() {
            at += 1;
            continue;
        }
        if bytes.get(at..at + 2) == Some(b"//") {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1
            }
            continue;
        }
        if bytes.get(at..at + 2) == Some(b"/*") {
            at += 2;
            while bytes.get(at..at + 2) != Some(b"*/") {
                if at >= bytes.len() {
                    return None;
                }
                at += 1
            }
            at += 2;
            continue;
        }
        let identifier = c.is_ascii_alphabetic() || c == b'_';
        if identifier {
            at += 1;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1
            }
        } else if c == b'"' || c == b'\'' {
            at += 1;
            while *bytes.get(at)? != c {
                if bytes[at] == b'\\' {
                    at += 1;
                    bytes.get(at)?;
                }
                at += 1
            }
            at += 1;
        } else if c.is_ascii_digit() {
            at += 1;
            while at < bytes.len()
                && (bytes[at].is_ascii_alphanumeric()
                    || matches!(bytes[at], b'_' | b'.')
                    || matches!(bytes[at], b'+' | b'-')
                        && matches!(bytes[at - 1], b'e' | b'E' | b'p' | b'P'))
            {
                at += 1
            }
        } else {
            if !c.is_ascii() {
                return None;
            }
            at += if bytes.get(at..at + 2) == Some(b"->") {
                2
            } else {
                1
            };
        }
        visit(Token {
            start,
            end: at,
            identifier,
        })?;
    }
    Some(())
}

pub(super) fn function_body(code: &str, tokens: &[Token]) -> Option<Range<usize>> {
    for start in 0..tokens.len().saturating_sub(2) {
        let scalar = tokens[start].text(code) == "uint64_t";
        let result = start > 0
            && tokens[start - 1].text(code) == "struct"
            && tokens[start].text(code) == "nirvana_result";
        if !(scalar || result)
            || tokens[start + 1].text(code) != "nirvana_readable"
            || tokens[start + 2].text(code) != "("
        {
            continue;
        }
        let mut at = start + 3;
        let mut depth = 1usize;
        while depth > 0 {
            match tokens.get(at)?.text(code) {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            at += 1;
        }
        if tokens.get(at)?.text(code) != "{" {
            continue;
        }
        let begin = at + 1;
        at += 1;
        depth = 1;
        while depth > 0 {
            match tokens.get(at)?.text(code) {
                "{" => depth += 1,
                "}" => depth -= 1,
                _ => {}
            }
            at += 1;
        }
        return Some(begin..at - 1);
    }
    None
}

pub(super) fn name_operations(code: &str) -> bool {
    let mut definition = false;
    for line in code.lines() {
        let line = line.trim_start();
        let directive = line.strip_prefix('#').map(str::trim_start);
        let rest = if let Some(rest) = directive.and_then(|s| s.strip_prefix("define")) {
            definition = true;
            rest
        } else {
            line
        };
        if definition && rest.contains('#') {
            return true;
        }
        definition = definition && line.trim_end().ends_with('\\');
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_complete_helper_calls_are_dependencies() {
        let code = r#"
            // nv_unused(u)
            return nv_run /* nirvana_load(foo) */ (nirvana_load64(s, 3), "nv_movs(", my_nirvana_store());
            nv_posix_call(s, "quoted \" nirvana_sext8(");
            other = nv_movs; ch='(';
        "#;
        assert_eq!(
            helper_calls(code),
            Some(BTreeSet::from([
                "nv_run",
                "nirvana_load64",
                "nv_posix_call"
            ]))
        );
        assert!(helper_calls("/* unclosed").is_none());
    }
}
