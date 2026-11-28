#include "../fixture.h"

uint64_t fixture(uint64_t state[4]) {
    unsigned value = (unsigned)state[0];
    uint64_t count = value != 0 ? (uint64_t)__builtin_clz(value) : 32;
    state[2] = count;
    state[3] ^= count;
    return count;
}
