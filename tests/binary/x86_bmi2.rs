//! Scalar BMI2: decoding, architectural aliases, defined flags and read faults.
use nirvana::ir::{AccessKind, RunStatus, Width};
use nirvana::x86::{self, Operand, Operation, Shift};

#[path = "x86_bmi2/decode.rs"]
mod decode;
#[path = "x86_bmi2/native_misc.rs"]
mod native_misc;
#[path = "x86_bmi2/native_mulx.rs"]
mod native_mulx;
#[path = "x86_bmi2/semantics.rs"]
mod semantics;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Mulx,
    Shlx,
    Shrx,
    Sarx,
    Bzhi,
}
const KINDS: [Kind; 5] = [Kind::Mulx, Kind::Shlx, Kind::Shrx, Kind::Sarx, Kind::Bzhi];
const VALUES: [u64; 7] = [
    0,
    1,
    0x8000_0000,
    0xffff_ffff,
    1 << 63,
    0x0123_4567_89ab_cdef,
    u64::MAX,
];
const WIDTHS: [Width; 2] = [Width::U32, Width::U64];
const FLAGS: [(usize, u32); 6] = [
    (x86::CF, 0),
    (x86::PF, 2),
    (x86::ZF, 6),
    (x86::SF, 7),
    (x86::DF, 10),
    (x86::OF, 11),
];
impl Kind {
    fn encoding(self) -> (u8, u8) {
        match self {
            Self::Mulx => (0xf6, 3),
            Self::Shlx => (0xf7, 1),
            Self::Shrx => (0xf7, 3),
            Self::Sarx => (0xf7, 2),
            Self::Bzhi => (0xf5, 0),
        }
    }
}
fn code(kind: Kind, width: Width, destination: u8, extra: u8, source: u8, memory: bool) -> Vec<u8> {
    let (opcode, prefix) = kind.encoding();
    let extension = ((!(destination >> 3) & 1) << 7) | 0x40 | ((!(source >> 3) & 1) << 5) | 2;
    let fields = if width == Width::U64 { 0x80 } else { 0 } | ((!extra & 15) << 3) | prefix;
    let mut bytes = vec![
        0xc4,
        extension,
        fields,
        opcode,
        if memory { 0x40 } else { 0xc0 } | ((destination & 7) << 3) | (source & 7),
    ];
    if memory {
        if source & 7 == 4 {
            bytes.push(0x24);
        }
        bytes.push(0);
    }
    bytes.push(0xc3);
    bytes
}
fn input(pattern: u64) -> Vec<u64> {
    let mut r = (0..x86::REGISTER_COUNT)
        .map(|n| 0xabcd_1234_5678_9012u64.wrapping_add(n as u64 * 37))
        .collect::<Vec<_>>();
    for (n, (register, _)) in FLAGS.iter().enumerate() {
        r[*register] = (pattern >> n) & 1;
    }
    r
}
fn expected(
    kind: Kind,
    width: Width,
    destination: u8,
    extra: u8,
    source: u64,
    input: &[u64],
) -> Vec<u64> {
    let mut r = input.to_vec();
    let value = source & width.mask();
    let dst = usize::from(destination);
    let ex = usize::from(extra);
    if kind == Kind::Mulx {
        let product = u128::from(input[x86::RDX] & width.mask()) * u128::from(value);
        r[ex] = (product as u64) & width.mask();
        r[dst] = ((product >> width.bits()) as u64) & width.mask();
        return returned(r);
    }
    let count = (input[ex] & (u64::from(width.bits()) - 1)) as u32;
    r[dst] = match kind {
        Kind::Shlx => value.wrapping_shl(count) & width.mask(),
        Kind::Shrx => value >> count,
        Kind::Sarx => {
            if width == Width::U32 {
                ((value as u32 as i32) >> count) as u32 as u64
            } else {
                ((value as i64) >> count) as u64
            }
        }
        Kind::Bzhi => {
            let index = input[ex] & 255;
            let result = if index >= u64::from(width.bits()) {
                value
            } else {
                value & ((1u64 << index) - 1)
            };
            r[x86::CF] = u64::from(index >= u64::from(width.bits()));
            r[x86::ZF] = u64::from(result == 0);
            r[x86::SF] = (result >> (width.bits() - 1)) & 1;
            r[x86::OF] = 0;
            result
        }
        Kind::Mulx => unreachable!(),
    };
    returned(r)
}
fn returned(mut registers: Vec<u64>) -> Vec<u64> {
    registers[x86::RSP] = registers[x86::RSP].wrapping_add(8);
    registers
}
fn assert_arch(kind: Kind, actual: &[u64], expected: &[u64]) {
    assert_eq!(&actual[..16], &expected[..16]);
    for (register, _) in FLAGS {
        if kind != Kind::Bzhi || register != x86::PF {
            assert_eq!(
                actual[register], expected[register],
                "{kind:?} register{register}"
            );
        }
    }
}
