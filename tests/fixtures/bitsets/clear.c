#include "../fixture.h"

uint64_t fixture(uint64_t state[4]) {
    uint64_t value = state[0], bit = state[1] & 63;
    uint64_t old = (value >> bit) & 1;
    value &= ~(UINT64_C(1) << bit);
    state[0] = value;
    state[2] ^= old;
    return value;
}
