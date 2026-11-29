#include <stdint.h>

uint64_t fixture(uint64_t state[4]) {
    uint64_t left = state[0], right = state[1];
    __uint128_t product = (__uint128_t)left * right;
    uint64_t low = (uint64_t)product, high = (uint64_t)(product >> 64);
    state[2] = low;
    state[3] = high;
    return low ^ high;
}
