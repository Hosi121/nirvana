#include <stdint.h>

uint64_t fixture(uint64_t state[4]) {
    unsigned count = (unsigned)state[1] & 63;
    uint64_t mask = (UINT64_C(1) << count) - 1;
    uint64_t value = state[0] & mask;
    state[2] = value;
    state[3] ^= value;
    return value;
}
