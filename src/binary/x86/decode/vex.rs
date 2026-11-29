//! Scalar BMI2 encodings. VEX register extensions reuse the ordinary ModRM/SIB
//! decoder; every accepted form has 64-bit addressing and 32/64-bit operands.
use super::*;

impl Decoder<'_> {
    pub(super) fn vex_gpr(&mut self) -> Result<Operation, DecodeError> {
        if self.pos != 1 {
            return Err(self.error("legacy prefixes before scalar VEX are unsupported"));
        }
        let extension = self.byte()?;
        let fields = self.byte()?;
        // 0F38 map, L=0. Other VEX maps/vector lengths keep their own models.
        if extension & 31 != 2 || fields & 4 != 0 {
            return Err(self.error("unsupported scalar VEX map or vector length"));
        }
        self.rex = ((fields >> 4) & 8) | ((!extension >> 5) & 7);
        self.rex_seen = true;
        let width = self.width();
        let extra = self.register((!fields >> 3) & 15, width);
        let opcode = self.byte()?;
        let prefix = fields & 3;
        match (opcode, prefix) {
            (0xf6, 3) => {
                let (high, source, _) = self.modrm(width)?;
                Ok(Operation::Mulx {
                    high,
                    low: extra,
                    source,
                })
            }
            (0xf7, prefix @ 1..=3) => {
                let kind = match prefix {
                    1 => Shift::Left,
                    2 => Shift::ArithmeticRight,
                    _ => Shift::Right,
                };
                let (destination, source, _) = self.modrm(width)?;
                Ok(Operation::ShiftWithoutFlags {
                    kind,
                    destination,
                    source,
                    count: extra,
                })
            }
            (0xf5, 0) => {
                let (destination, source, _) = self.modrm(width)?;
                Ok(Operation::ZeroHighBits {
                    destination,
                    source,
                    index: extra,
                })
            }
            _ => Err(self.error("unsupported scalar VEX opcode or mandatory prefix")),
        }
    }
}
