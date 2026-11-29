use super::*;

#[test]
fn executable_gpr_writes_retire_literal_arguments_and_keep_unrelated_registers() {
    let cases = [
        ("lea .Lone(%rip),%rdi\nshld $1,%rax,%rdi", false),
        ("lea .Lone(%rip),%rdi\nshrd $1,%rax,%rdi", false),
        ("lea .Lone(%rip),%rdi\nbts $6,%rdi", false),
        ("lea .Lone(%rip),%rdi\nbtr $6,%rdi", false),
        ("lea .Lone(%rip),%rdi\nbtc $6,%rdi", false),
        ("lea .Lone(%rip),%rax\ndiv %rcx\nmov %rax,%rdi", false),
        ("lea .Lone(%rip),%rdx\nidiv %rcx\nmov %rdx,%rdi", false),
        ("lea .Lone(%rip),%rax\ndiv %cl\nmov %rax,%rdi", false),
        ("lea .Lone(%rip),%rdx\ncqo\nmov %rdx,%rdi", false),
        ("lea .Lone(%rip),%rdx\ncltd\nmov %rdx,%rdi", false),
        ("lea .Lone(%rip),%rdx\ncwtd\nmov %rdx,%rdi", false),
        ("lea .Lone(%rip),%rdi\nbt $6,%rdi", true),
        ("lea .Lone(%rip),%rdi\nshld $1,%rax,%r8", true),
        ("lea .Lone(%rip),%rdi\nbts $6,%r8", true),
        ("lea .Lone(%rip),%rdi\ndiv %rcx", true),
        ("lea .Lone(%rip),%rdi\ncqo", true),
        ("lea .Lone(%rip),%rdx\ndiv %cl\nmov %rdx,%rdi", true),
        ("lea .Lone(%rip),%rdx\nimul %cl\nmov %rdx,%rdi", true),
    ];
    for (body, preserved) in cases {
        let report = analyze(&format!("{body}\ncall puts@PLT\nret"));
        assert_eq!(
            hint(&report, 0).as_deref(),
            preserved.then_some("puts(\"first\")"),
            "{body}"
        );
    }
}

#[test]
fn overwritten_function_addresses_are_retired_before_indirect_call_resolution() {
    for (body, retained) in [
        ("movabs $puts,%rax\nshld $1,%rcx,%rax", false),
        ("movabs $puts,%rax\nbtc $6,%rax", false),
        ("movabs $puts,%rdx\ncqo\nmov %rdx,%rax", false),
        ("movabs $puts,%rax\ndiv %rcx", false),
        ("movabs $puts,%rax\nbt $6,%rax", true),
        ("movabs $puts,%rax\nbts $6,%r8", true),
    ] {
        let report = analyze(&format!("{body}\ncall *%rax\nret"));
        assert_eq!(report.calls.len(), 1);
        assert_eq!(
            matches!(&report.calls[0].target, Some(Target::External { name, addend: 0 }) if name == "puts"),
            retained,
            "{body}"
        );
    }
}
