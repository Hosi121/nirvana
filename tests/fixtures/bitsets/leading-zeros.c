#include "../fixture.h"

uint64_t fixture(uint64_t state[4]) {
    uint64_t value = (uint64_t)state[0];
    uint64_t count = value != 0 ? (uint64_t)__builtin_clzll(value) : 64;
    state[2] = count;
    state[3] ^= count;
    return count;
}
