#include "../fixture.h"

uint64_t fixture(uint64_t state[4]) {
    uint64_t count = (unsigned)__builtin_popcount((unsigned)state[0]);
    state[0] = count;
    state[3] ^= count;
    return count;
}
