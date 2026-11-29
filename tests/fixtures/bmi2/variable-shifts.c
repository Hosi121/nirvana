#include <stdint.h>

uint64_t fixture(uint64_t state[4]) {
    uint64_t value = state[0];
    unsigned count = (unsigned)state[1] & 63;
    uint64_t left = value << count, right = value >> count;
    uint64_t signed_right = (uint64_t)((int64_t)value >> count);
    state[2] = left;
    state[3] = right ^ signed_right;
    return left ^ state[3];
}
