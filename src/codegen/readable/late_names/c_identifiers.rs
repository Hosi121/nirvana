//! Capture-free identifier changes in this backend's generated C function.
//! Literals, comments, member names and type definitions keep their spelling.
//! Ambiguous globals, goto targets and preprocessor name operations decline.
use std::collections::{BTreeMap, BTreeSet};

use super::super::c_tokens::{MAX_BYTES, function_body, name_operations, tokens};

pub(super) fn rename(
    code: &str,
    candidates: &[(String, &'static str)],
) -> Option<(String, BTreeMap<String, String>)> {
    if candidates.len() > 4096 || name_operations(code) {
        return None;
    }
    let tokens = tokens(code)?;
    let body = function_body(code, &tokens)?;
    let mut outside = BTreeSet::new();
    let mut used = BTreeSet::new();
    let mut labels = BTreeSet::new();
    for (index, token) in tokens.iter().enumerate() {
        if !token.identifier {
            continue;
        }
        let name = token.text(code);
        used.insert(name);
        if !body.contains(&index) {
            outside.insert(name);
        }
        if index > 0 && tokens[index - 1].text(code) == "goto" {
            labels.insert(name);
        }
    }
    let mut spans = Vec::new();
    let mut types = vec![false];
    for index in body.clone() {
        let token = tokens[index];
        let text = token.text(code);
        if matches!(
            text,
            "#" | "asm" | "__asm__" | "__asm" | "offsetof" | "__builtin_offsetof"
        ) {
            return None;
        }
        if text == "{" {
            let previous = tokens[index - 1].text(code);
            let is_type = matches!(previous, "struct" | "union" | "enum")
                || index >= 2
                    && tokens[index - 1].identifier
                    && matches!(tokens[index - 2].text(code), "struct" | "union" | "enum");
            types.push(*types.last()? || is_type);
        } else if text == "}" {
            types.pop()?;
        } else if token.identifier && !*types.last()? {
            let previous = tokens[index - 1].text(code);
            if !matches!(previous, "." | "->" | "struct" | "union" | "enum" | "goto") {
                spans.push(token);
            }
        }
    }
    let present: BTreeSet<_> = spans.iter().map(|token| token.text(code)).collect();
    let mut renames = BTreeMap::new();
    let mut assigned = BTreeSet::new();
    let mut serials = BTreeMap::<_, usize>::new();
    for (old, stem) in candidates {
        if !present.contains(old.as_str())
            || outside.contains(old.as_str())
            || labels.contains(old.as_str())
        {
            continue;
        }
        let mut name = (*stem).to_string();
        while used.contains(name.as_str()) || assigned.contains(&name) {
            let serial = serials.entry(*stem).or_default();
            name = format!("{stem}{serial}");
            *serial += 1;
        }
        assigned.insert(name.clone());
        renames.insert(old.clone(), name);
    }
    let mut result = String::new();
    let mut copied = 0;
    for token in spans {
        let Some(name) = renames.get(token.text(code)) else {
            continue;
        };
        let added = token.start.checked_sub(copied)?.checked_add(name.len())?;
        if result.len().checked_add(added)? > MAX_BYTES {
            return None;
        }
        result.push_str(&code[copied..token.start]);
        result.push_str(name);
        copied = token.end;
    }
    if result.len().checked_add(code.len() - copied)? > MAX_BYTES {
        return None;
    }
    result.push_str(&code[copied..]);
    Some((result, renames))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn replace(code: &str) -> Option<String> {
        rename(code, &[("value0".into(), "bit_count")]).map(|r| r.0)
    }

    #[test]
    fn locals_change_while_literals_comments_and_field_names_keep_their_spelling() {
        let code = "uint64_t nirvana_readable(uint64_t arg0) { struct view { uint64_t value0; }; struct view obj = {.value0=3}; uint64_t value0=arg0; /* value0 */ return value0+obj.value0+sizeof(\"value0 日本語\\\"\"); }";
        let changed = replace(code).unwrap();
        assert!(changed.contains("uint64_t bit_count=arg0"));
        assert!(changed.contains("return bit_count+obj.value0"));
        for unchanged in [
            "uint64_t value0;",
            ".value0=3",
            "/* value0 */",
            "\"value0 日本語\\\"\"",
        ] {
            assert!(changed.contains(unchanged), "{unchanged}");
        }
    }

    #[test]
    fn fresh_names_avoid_existing_identifiers_and_unsafe_globals_and_labels_decline() {
        let code = "uint64_t nirvana_readable(uint64_t bit_count) { uint64_t value0=1; return value0+bit_count; }";
        assert!(
            replace(code)
                .unwrap()
                .contains("return bit_count0+bit_count")
        );
        for code in [
            "uint64_t value0; uint64_t nirvana_readable(void) { uint64_t value0=3; return value0; }",
            "uint64_t nirvana_readable(void) { uint64_t value0=3; goto value0; value0: return value0; }",
        ] {
            assert_eq!(replace(code).unwrap(), code);
        }
    }

    #[test]
    fn name_observing_macros_and_unsupported_or_incomplete_syntax_keep_the_original() {
        for code in [
            "#define STRING(x) #x\nuint64_t nirvana_readable(void) { uint64_t value0=3; return value0; }",
            "# define STRING(x) #x\nuint64_t nirvana_readable(void) { uint64_t value0=3; return value0; }",
            "uint64_t nirvana_readable(void) { return offsetof(struct s, value0); }",
            "uint64_t nirvana_readable(void) { uint64_t value0=3; /*",
            "uint64_t nirvana_readable(void) { return \"unterminated; }",
        ] {
            assert!(replace(code).is_none());
        }
    }
}
