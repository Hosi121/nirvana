use super::*;

fn relocate(code: &str, candidates: &[(&str, String)]) -> Option<String> {
    relocate_scoped(code, candidates, false)
}

#[test]
fn move_to_the_block_that_owns_all_uses_on_every_visit() {
    let candidates = [("value0", "uint64_t".into())];
    let old = code(
        "    uint64_t value0;\n    while (input) {\n        value0 = read8(input);\n        if (value0) { consume(value0); }\n    }\n    return input;",
    );
    let new = relocate_scoped(&old, &candidates, true).unwrap();
    assert_eq!(
        new,
        old.replace("    uint64_t value0;\n", "")
            .replace("value0 =", "uint64_t value0 =")
    );
    assert_eq!(relocate_scoped(&new, &candidates, true).unwrap(), new);
    assert_eq!(relocate(&old, &candidates).unwrap(), old);
}

#[test]
fn reject_cross_scope_lifetimes_skipped_definitions_and_escaping_addresses() {
    for body in [
        "while (input) { value0 = input; } return value0;",
        "if (input) { value0 = input; } else { return value0; }",
        "if (input) { value0 = input; } if (!input) { value0 = 3; }",
        "while (input) { value0 = value0 + input; }",
        "while (input) { if (input) value0 = input; }",
        "while (input) { value0 = input; save(&(value0)); }",
        "switch (input) { case 1: ; value0 = input; default: consume(value0); }",
        "for (; value0 = input;) { consume(value0); }",
    ] {
        let old = code(&format!("    uint64_t value0;\n    {body}"));
        assert_eq!(
            relocate_scoped(&old, &[("value0", "uint64_t".into())], true).unwrap(),
            old,
            "{body}"
        );
    }
}

fn code(body: &str) -> String {
    format!("uint64_t nirvana_readable(uint64_t input) {{\n{body}\n}}\n")
}
fn relocate_one(body: &str) -> Option<String> {
    relocate(&code(body), &[("value0", "uint64_t".into())])
}

#[test]
fn first_root_assignment_after_control_becomes_the_initializer_and_is_idempotent() {
    for control in [
        "if (input) { call(); }",
        "while (input) { call(); }",
        "(void)input;",
    ] {
        let old = code(&format!(
            "    uint64_t value0;\n    {control}\n    value0 = input + 1;\n    return value0;"
        ));
        let candidates = [("value0", "uint64_t".into())];
        let new = relocate(&old, &candidates).unwrap();
        assert_eq!(
            new,
            old.replace("    uint64_t value0;\n", "")
                .replace("    value0 =", "    uint64_t value0 =")
        );
        assert!(new.len() < old.len());
        assert_eq!(relocate(&new, &candidates).unwrap(), new);
    }
}

#[test]
fn every_earlier_nested_use_write_address_or_condition_keeps_the_declaration() {
    for prior in [
        "if (value0) { call(); }",
        "if (input) { call(value0); }",
        "if (input) { value0 = input; }",
        "while (input) { call(value0); }",
        "if (input) { *value0 = input; }",
        "if (input) { call(object.value0); }",
        "if (input) { call(object->value0); }",
    ] {
        let old =
            format!("    uint64_t value0;\n    {prior}\n    value0 = input;\n    return value0;");
        assert_eq!(relocate_one(&old).unwrap(), code(&old), "{prior}");
    }
}

#[test]
fn declarations_keep_initializer_grammar_labels_and_c_scope() {
    for site in [
        "value0 = value0 + 1;",
        "value0 = input, call();",
        "value0 += input;",
        "value0 == input;",
        "label: value0 = input;",
        "if (input) value0 = input;",
        "for (; value0 = input;) { break; }",
        "if (input) { value0 = input; }",
    ] {
        let old = format!("    uint64_t value0;\n    {site}\n    return value0;");
        assert_eq!(relocate_one(&old).unwrap(), code(&old), "{site}");
    }
    for site in [
        "label: ; value0 = input;",
        "value0 = (input, call());",
        "value0 = input ? call(1, 2) : call(3, 4);",
    ] {
        let old = format!("    uint64_t value0;\n    {site}\n    return value0;");
        assert_ne!(relocate_one(&old).unwrap(), code(&old), "{site}");
    }
}

#[test]
fn comments_literals_crlf_and_fixed_address_types_keep_their_bytes() {
    let old = "uint64_t nirvana_readable(uint64_t input) {\r\n    nirvana_u64_address pointer0;\r\n    if (input) { log(\"pointer0 { ; =\"); /* pointer0 */ }\r\n    pointer0 = input;\r\n    return pointer0;\r\n}\r\n";
    let new = relocate(old, &[("pointer0", "nirvana_u64_address".into())]).unwrap();
    assert_eq!(
        new,
        old.replace("    nirvana_u64_address pointer0;\r\n", "")
            .replace("    pointer0 =", "    nirvana_u64_address pointer0 =")
    );
}

#[test]
fn macros_globals_shadowing_and_nonbare_declarations_decline() {
    for body in [
        "uint64_t value0, other;\nvalue0 = input;",
        "volatile uint64_t value0;\nvalue0 = input;",
        "uint64_t value0; /* retain this comment */\nvalue0 = input;",
        "uint64_t value0;\nif (input) { uint64_t value0 = input; }\nvalue0 = input;",
    ] {
        assert_eq!(relocate_one(body).unwrap(), code(body));
    }
    let body = code("uint64_t value0;\nif (input) { call(); }\nvalue0 = input;\nreturn value0;");
    let old = format!("#define OBSERVE() value0\n{body}");
    assert_eq!(
        relocate(&old, &[("value0", "uint64_t".into())]).unwrap(),
        old
    );
    let old = format!("#define CAT(a,b) a ## b\n{body}");
    assert!(relocate(&old, &[("value0", "uint64_t".into())]).is_none());
    assert!(relocate_one("uint64_t value0;\n#if FLAG\ncall();\n#endif\nvalue0 = input;").is_none());
    assert!(
        relocate_one("uint64_t value0;\ngoto after;\nvalue0 = input;\nafter: return value0;")
            .is_none()
    );
}

#[test]
fn region_gotos_must_not_bypass_a_local_initializer() {
    let region = |body: &str| {
        let input = code(&format!("    uint64_t value0;\n{body}"));
        let output = relocate_scoped(&input, &[("value0", "uint64_t".into())], true).unwrap();
        (input, output)
    };
    for body in [
        "    goto shared;\n    value0 = input;\nshared:; return value0;",
        "    goto shared;\n    for (;;) { value0 = input; shared:; use(value0); }",
        "    goto start;\nstart:; value0 = input; save(&value0);",
        "    goto start;\nstart:; if (input) { value0 = input; } return value0;",
    ] {
        let (input, output) = region(body);
        assert_eq!(input, output);
    }
    for body in [
        "    goto start;\nstart:; value0 = input; return value0;",
        "    for (;;) { value0 = input; use(value0); goto end; } end:; return 0;",
        "    value0 = input; if(value0) goto end; use(value0); end:; return 0;",
        "    switch (input) { case 1: { value0 = input; use(value0); } default: break; }",
    ] {
        let (_, output) = region(body);
        assert!(output.contains("uint64_t value0 = input;"), "{output}");
    }
}
