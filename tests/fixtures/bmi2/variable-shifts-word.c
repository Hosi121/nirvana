#include <stdint.h>

uint64_t fixture(uint64_t state[4]) {
    uint32_t value = (uint32_t)state[0];
    unsigned count = (unsigned)state[1] & 31;
    uint32_t left = value << count, right = value >> count;
    uint32_t signed_right = (uint32_t)((int32_t)value >> count);
    state[2] = left;
    state[3] = right ^ signed_right;
    return (state[2] << 32) ^ state[3];
}
