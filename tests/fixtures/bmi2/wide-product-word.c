#include <stdint.h>

uint64_t fixture(uint64_t state[4]) {
    uint32_t left = (uint32_t)state[0], right = (uint32_t)state[1];
    uint64_t product = (uint64_t)left * right;
    uint32_t low = (uint32_t)product, high = (uint32_t)(product >> 32);
    state[2] = low;
    state[3] = high;
    return low ^ ((uint64_t)high << 32);
}
