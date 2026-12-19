//! Relocate bare declarations to their first standalone assignment in the
//! final C text. Every earlier lexical use blocks the move, including nested
//! control. Types, expressions, evaluation sites and candidate scores stay fixed.
//! Run after loop rewrites, which can remove or relocate earlier AST sites.
//! For an entry region, keep a declaration in place if a label could
//! enter between its proposed initializer and any later use.
use super::c_tokens::{Token, function_body, name_operations, tokens};
use super::*;

#[cfg(test)]
mod tests;

const MAX_LOCALS: usize = 4096;
const MAX_DEPTH: usize = 256;

#[derive(Clone, Copy)]
struct Mention {
    index: usize,
    scope: Option<usize>,
}
#[derive(Default)]
struct Occurrences {
    first: Option<Mention>,
    next: Option<Mention>,
    last: usize,
    addressed: bool,
    outside: bool,
}

pub(super) fn finish(mut output: ReadableC, nested: bool) -> ReadableC {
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
    if let Some(code) =
        relocate_tracked(&output.code, &candidates, nested, &mut output.result_sites)
        && code != output.code
    {
        output.selection_cost = Some(super::pipeline::render_cost(&output));
        output.code = code;
    }
    output
}

#[cfg(test)]
fn relocate_scoped(code: &str, candidates: &[(&str, String)], nested: bool) -> Option<String> {
    relocate_tracked(code, candidates, nested, &mut sites::Sites::default())
}

fn relocate_tracked(
    code: &str,
    candidates: &[(&str, String)],
    nested: bool,
    locations: &mut sites::Sites,
) -> Option<String> {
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
    let root = body.start.checked_sub(1)?;
    let mut jump_entries = false;
    let mut labels = BTreeSet::new();
    let mut scopes = vec![root];
    let mut ends = BTreeMap::new();
    let (mut parens, mut brackets) = (0usize, 0usize);
    for (index, token) in tokens.iter().enumerate() {
        let text = token.text(code);
        if body.contains(&index) {
            match text {
                "goto" if nested => jump_entries = true,
                // Treat every colon as a potential target. This also
                // declines some harmless ternary expressions.
                ":" if nested => {
                    labels.insert(index);
                }
                "#" | "goto" | "asm" | "__asm__" | "__asm" | "offsetof" | "__builtin_offsetof" => {
                    return None;
                }
                // A case label can be entered without executing the first
                // assignment in its enclosing block.
                "case" | "default" => jump_entries = true,
                "{" => scopes.push(index),
                "}" => {
                    ends.insert(scopes.pop()?, index);
                }
                "(" => parens = parens.checked_add(1)?,
                ")" => parens = parens.checked_sub(1)?,
                "[" => brackets = brackets.checked_add(1)?,
                "]" => brackets = brackets.checked_sub(1)?,
                _ => {}
            }
            if scopes.len() > MAX_DEPTH || parens > MAX_DEPTH || brackets > MAX_DEPTH {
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
                    scope: (parens == 0 && brackets == 0).then_some(*scopes.last()?),
                };
                mentions.last = index;
                // No shorter automatic lifetime for address-taken locals.
                // Conservatively include binary '&' and extra parentheses.
                mentions.addressed |= tokens[..index]
                    .iter()
                    .rev()
                    .find(|t| t.text(code) != "(")
                    .is_some_and(|t| t.text(code) == "&");
                if mentions.first.is_none() {
                    mentions.first = Some(mention);
                } else if mentions.next.is_none() {
                    mentions.next = Some(mention);
                }
            }
        }
    }
    if scopes.as_slice() != [root] || parens != 0 || brackets != 0 {
        return None;
    }
    let mut edits = Vec::new();
    for (name, ty) in candidates {
        let seen = occurrences.get(name)?;
        let (Some(first), Some(next)) = (seen.first, seen.next) else {
            continue;
        };
        if seen.outside || first.scope != Some(root) || first.index == 0 {
            continue;
        }
        let Some(scope) = next.scope else { continue };
        // The first mention after the declaration must define the value
        // on every visit to this block. Every later mention must stay inside
        // its exact lexical extent, including uses in deeper branches.
        if scope != root && (!nested || seen.addressed || seen.last >= *ends.get(&scope)?) {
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
        if jump_entries && (seen.addressed || labels.range(assign..=seen.last).next().is_some()) {
            continue;
        }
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
    for (range, replacement) in &edits {
        if range.start < copied || range.end > code.len() {
            return None;
        }
        result.push_str(&code[copied..range.start]);
        result.push_str(replacement);
        copied = range.end;
    }
    result.push_str(&code[copied..]);
    // The only line-count changes here are removed declarations.
    locations.rewrite(
        code,
        edits
            .into_iter()
            .filter(|(_, s)| s.is_empty())
            .map(|(r, _)| (r, false)),
    );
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
