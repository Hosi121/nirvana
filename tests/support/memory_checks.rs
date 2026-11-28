//! Small effect programs shared by IR and C span-check comparisons.
use nirvana::ir::{
    AccessKind, AccessSize, Assignment, BinaryOp as B, Control, Expr, IrInstruction, MemoryCheck,
    Place, Program, Reg, Width,
};

fn r(n: usize) -> Expr {
    Expr::Register(Reg(n))
}
fn k(n: u64) -> Expr {
    Expr::Const(n)
}
fn check(access: AccessKind) -> MemoryCheck {
    MemoryCheck::new(AccessSize::new(16).unwrap(), 16, access).unwrap()
}
fn expression(value: Expr) -> Program {
    Program::new(
        4096,
        32,
        vec![IrInstruction {
            address: 4096,
            size: 1,
            assignments: vec![Assignment {
                destination: Reg(0).into(),
                value,
            }],
            control: Control::Return(r(0)),
        }],
    )
    .unwrap()
}
pub fn guarded_store(check: MemoryCheck) -> Program {
    Program::new(
        4096,
        32,
        vec![IrInstruction {
            address: 4096,
            size: 1,
            assignments: vec![
                Assignment {
                    destination: Reg(0).into(),
                    value: Expr::check_memory(r(7), check),
                },
                Assignment {
                    destination: Place::Memory {
                        address: r(0),
                        width: Width::U64,
                    },
                    value: k(0x1122334455667788),
                },
                Assignment {
                    destination: Place::Memory {
                        address: Expr::binary(B::Add, r(0), k(8)),
                        width: Width::U64,
                    },
                    value: k(0x99aabbccddeeff00),
                },
            ],
            control: Control::Return(k(42)),
        }],
    )
    .unwrap()
}
pub fn cases() -> Vec<(&'static str, Program)> {
    let guarded = || Expr::check_memory(r(7), check(AccessKind::Read));
    let mut unused = expression(guarded());
    let mut code = unused.instructions().to_vec();
    code[0].control = Control::Return(k(42));
    unused = Program::new(4096, 32, code).unwrap();
    let store = Program::new(
        4096,
        32,
        vec![IrInstruction {
            address: 4096,
            size: 1,
            assignments: vec![Assignment {
                destination: Place::Memory {
                    address: k(u64::MAX),
                    width: Width::U64,
                },
                value: guarded(),
            }],
            control: Control::Return(k(42)),
        }],
    )
    .unwrap();
    vec![
        ("bundle", guarded_store(check(AccessKind::Write))),
        ("unused", unused),
        (
            "zero-product",
            expression(Expr::binary(B::Mul, k(0), guarded())),
        ),
        (
            "lazy",
            expression(Expr::select(
                Expr::binary(B::Eq, r(7), k(0)),
                k(42),
                guarded(),
            )),
        ),
        (
            "guard-before-read",
            expression(Expr::binary(
                B::Add,
                guarded(),
                Expr::load(k(u64::MAX), Width::U8),
            )),
        ),
        (
            "read-before-guard",
            expression(Expr::binary(
                B::Add,
                Expr::load(k(u64::MAX), Width::U8),
                guarded(),
            )),
        ),
        ("destination-before-guard", store),
    ]
}
