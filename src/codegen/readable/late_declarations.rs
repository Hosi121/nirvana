//! Relocate bare declarations to the first standalone root assignment in the
//! final C text. Every earlier lexical use blocks the move, including nested
//! control. Types, expressions, evaluation sites and candidate scores stay fixed.
//! Run after loop rewrites, which can remove or relocate earlier AST sites.
//! Goto layouts retain their existing function-scope declaration plan.
use super::c_tokens::{Token, function_body, name_operations, tokens};
use super::*;

#[cfg(test)]
mod tests;

const MAX_LOCALS: usize = 4096;
const MAX_DEPTH: usize = 256;

#[derive(Clone, Copy)]
struct Mention {
    index: usize,
    root: bool,
}
#[derive(Default)]
struct Occurrences {
    first: Option<Mention>,
    next: Option<Mention>,
    outside: bool,
}

pub(super) fn finish(mut output: ReadableC) -> ReadableC {
    let candidates: Vec<_> = output
        .locals
        .iter()
        .map(|local| {
            (
                local.name.as_str(),
                local_type(local.width, local.address_width, local.signed_width),
            )
        })
        .collect();
    if let Some(code) = relocate(&output.code, &candidates)
        && code != output.code
    {
        output.selection_cost = Some(super::pipeline::render_cost(&output));
        output.code = code;
    }
    output
}

fn relocate(code: &str, candidates: &[(&str, String)]) -> Option<String> {
    if candidates.is_empty() || candidates.len() > MAX_LOCALS || name_operations(code) {
        return None;
    }
    let tokens = tokens(code)?;
    let body = function_body(code, &tokens)?;
    let mut occurrences: BTreeMap<_, _> = candidates
        .iter()
        .map(|(name, _)| (*name, Occurrences::default()))
        .collect();
    if occurrences.len() != candidates.len() {
        return None;
    }
    let (mut braces, mut parens, mut brackets) = (1usize, 0usize, 0usize);
    for (index, token) in tokens.iter().enumerate() {
        let text = token.text(code);
        if body.contains(&index) {
            match text {
                "#" | "goto" | "asm" | "__asm__" | "__asm" | "offsetof" | "__builtin_offsetof" => {
                    return None;
                }
                "{" => braces = braces.checked_add(1)?,
                "}" => braces = braces.checked_sub(1)?,
                "(" => parens = parens.checked_add(1)?,
                ")" => parens = parens.checked_sub(1)?,
                "[" => brackets = brackets.checked_add(1)?,
                "]" => brackets = brackets.checked_sub(1)?,
                _ => {}
            }
            if braces > MAX_DEPTH || parens > MAX_DEPTH || brackets > MAX_DEPTH {
                return None;
            }
        }
        if !token.identifier {
            continue;
        }
        if let Some(mentions) = occurrences.get_mut(text) {
            if !body.contains(&index) {
                mentions.outside = true;
            } else {
                let mention = Mention {
                    index,
                    root: braces == 1 && parens == 0 && brackets == 0,
                };
                if mentions.first.is_none() {
                    mentions.first = Some(mention);
                } else if mentions.next.is_none() {
                    mentions.next = Some(mention);
                }
            }
        }
    }
    if braces != 1 || parens != 0 || brackets != 0 {
        return None;
    }
    let mut edits = Vec::new();
    for (name, ty) in candidates {
        let seen = occurrences.get(name)?;
        let (Some(first), Some(next)) = (seen.first, seen.next) else {
            continue;
        };
        if seen.outside || !first.root || !next.root || first.index == 0 {
            continue;
        }
        let type_token = tokens[first.index - 1];
        let Some(semicolon) = tokens.get(first.index + 1) else {
            continue;
        };
        if type_token.text(code) != ty || semicolon.text(code) != ";" {
            continue;
        }
        let start = code[..type_token.start].rfind('\n').map_or(0, |at| at + 1);
        let end = code[semicolon.end..]
            .find('\n')
            .map_or(code.len(), |at| semicolon.end + at + 1);
        if !code[start..type_token.start].trim().is_empty()
            || !code[semicolon.end..end].trim().is_empty()
        {
            continue;
        }
        let assign = next.index;
        if !matches!(
            tokens.get(assign.wrapping_sub(1))?.text(code),
            "{" | "}" | ";"
        ) || tokens.get(assign + 1)?.text(code) != "="
            || tokens.get(assign + 2)?.text(code) == "="
            || !assignment(code, &tokens, assign + 2, body.end, name)
        {
            continue;
        }
        edits.push((start..end, String::new()));
        edits.push((tokens[assign].start..tokens[assign].start, format!("{ty} ")));
    }
    edits.sort_by_key(|(range, _)| (range.start, range.end));
    let mut result = String::with_capacity(code.len());
    let mut copied = 0;
    for (range, replacement) in edits {
        if range.start < copied || range.end > code.len() {
            return None;
        }
        result.push_str(&code[copied..range.start]);
        result.push_str(&replacement);
        copied = range.end;
    }
    result.push_str(&code[copied..]);
    Some(result)
}

fn assignment(code: &str, tokens: &[Token], begin: usize, end: usize, name: &str) -> bool {
    let mut closing = Vec::new();
    for token in &tokens[begin..end] {
        let text = token.text(code);
        if token.identifier && text == name {
            return false;
        }
        match text {
            "(" => closing.push(")"),
            "[" => closing.push("]"),
            "{" => closing.push("}"),
            ")" | "]" | "}" if closing.pop() != Some(text) => return false,
            ";" if closing.is_empty() => return true,
            "," if closing.is_empty() => return false,
            _ => {}
        }
        if closing.len() > MAX_DEPTH {
            return false;
        }
    }
    false
}
