#include "../fixture.h"

uint64_t fixture(uint64_t state[4]) {
    uint64_t count = (uint64_t)__builtin_popcountll(state[0]);
    state[2] = count;
    state[3] += count;
    return count;
}
