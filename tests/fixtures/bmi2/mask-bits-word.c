#include <stdint.h>

uint64_t fixture(uint64_t state[4]) {
    unsigned count = (unsigned)state[1] & 31;
    uint32_t mask = (UINT32_C(1) << count) - 1;
    uint32_t value = (uint32_t)state[0] & mask;
    state[2] = value;
    state[3] += value;
    return value;
}
