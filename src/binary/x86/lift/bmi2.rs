//! BMI2 GPR operations lower to the shared scalar bit-vector vocabulary.
use super::*;

impl Lifter {
    pub(super) fn mulx(&mut self, high: Register, low: Register, source: Operand) {
        let width = high.width;
        self.set(A, mask(r(RDX), width));
        self.set(V, self.read(source));
        self.set(LOW, b(B::Mul, r(A), r(V)));
        self.set(
            HIGH,
            if width == Width::U64 {
                b(B::UMulHigh, r(A), r(V))
            } else {
                b(B::Shr, r(LOW), k(u64::from(width.bits())))
            },
        );
        // Freeze both inputs and both halves before either architectural write.
        // Intel specifies that the high half wins coincident destinations.
        self.write_register(low, r(LOW));
        self.write_register(high, r(HIGH));
    }

    pub(super) fn shift_without_flags(
        &mut self,
        kind: Shift,
        destination: Register,
        source: Operand,
        count: Register,
    ) {
        let width = destination.width;
        self.set(A, self.read(source));
        self.set(
            V,
            and(
                self.read(Operand::Register(count)),
                k(u64::from(width.bits() - 1)),
            ),
        );
        let value = match kind {
            Shift::Left => b(B::Shl, r(A), r(V)),
            Shift::Right => b(B::Shr, r(A), r(V)),
            Shift::ArithmeticRight => b(B::AShr, sext(r(A), width), r(V)),
        };
        // An explicit 32-bit destination is written even at count zero.
        self.write_register(destination, value);
    }

    pub(super) fn zero_high_bits(
        &mut self,
        destination: Register,
        source: Operand,
        index: Register,
    ) {
        let width = destination.width;
        self.set(A, self.read(source));
        self.set(V, and(self.read(Operand::Register(index)), k(255)));
        self.set(
            RESULT,
            Expr::select(
                b(B::Ult, r(V), k(u64::from(width.bits()))),
                and(r(A), sub(b(B::Shl, k(1), r(V)), k(1))),
                r(A),
            ),
        );
        self.write_register(destination, r(RESULT));
        self.set(CF, b(B::Ule, k(u64::from(width.bits())), r(V)));
        self.set(ZF, eq(r(RESULT), k(0)));
        self.set(SF, bit(r(RESULT), width.bits() - 1));
        self.set(OF, k(0));
    }
}
