//! Keep every field of the diagnostic IR. Rust's pretty Debug indents every
//! node of nested expressions, so a large module could be mostly indentation.
use nirvana::module_ir::{Instruction, Program};
use std::fmt::Write as _;
use std::io::{self, BufWriter, Write};

pub(super) fn write(program: &Program, output: impl Write) -> io::Result<()> {
    let mut out = BufWriter::new(output);
    for function in program.functions() {
        writeln!(
            out,
            "function {} at {:#x}, {} bytes",
            function.name, function.address, function.size
        )?;
    }
    for import in program.imports() {
        writeln!(out, "import {:?} at {:#x}", import.name, import.address)?;
    }
    write_instructions(program.instructions(), &mut out)?;
    out.flush()
}

fn write_instructions(code: &[Instruction], out: &mut impl Write) -> io::Result<()> {
    let mut line = String::new();
    for instruction in code {
        line.clear();
        write!(line, "{instruction:?}").expect("writing to a String cannot fail");
        // An unindented line starts a new instruction. Only replace existing
        // separators in the debug record. Symbol names never pass through here.
        let mut column = 0;
        for word in line.split(' ') {
            if column > 0 {
                if column + 1 + word.len() > 112
                    || matches!(word, "[Assignment" | "Assignment" | "control:" | "memory:")
                {
                    out.write_all(b"\n    ")?;
                    column = 4;
                } else {
                    out.write_all(b" ")?;
                    column += 1;
                }
            }
            out.write_all(word.as_bytes())?;
            column += word.len();
        }
        writeln!(out)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use nirvana::ir::{Assignment, BinaryOp, Control, Expr, IrInstruction, Reg};

    #[test]
    fn wrapping_preserves_complete_records_and_assignment_order() {
        let value = (0..12).fold(Expr::Register(Reg(1)), |v, i| {
            Expr::binary(BinaryOp::Add, v, Expr::Const(i))
        });
        let code = [
            Instruction::Core(IrInstruction {
                address: 8,
                size: 7,
                assignments: vec![
                    Assignment {
                        destination: Reg(1).into(),
                        value,
                    },
                    Assignment {
                        destination: Reg(2).into(),
                        value: Expr::Register(Reg(1)),
                    },
                ],
                control: Control::Next,
            }),
            Instruction::Vector(
                nirvana::x86::decode_vector_at(&[0x66, 0x0f, 0xd4, 0x07], 15).unwrap(),
            ),
            Instruction::Return {
                address: 19,
                size: 1,
                extra_pop: 0,
            },
        ];
        let mut data = Vec::new();
        write_instructions(&code, &mut data).unwrap();
        let dump = String::from_utf8(data).unwrap();
        assert!(dump.lines().all(|line| line.len() <= 112));
        let records = code.iter().map(|i| format!("{i:?}\n")).collect::<String>();
        assert_eq!(dump.replace("\n    ", " "), records);
    }
}
