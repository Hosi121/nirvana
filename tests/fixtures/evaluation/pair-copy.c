#include "../fixture.h"

uint64_t fixture(uint64_t state[4]) {
    __builtin_memcpy(state, state + 2, 2 * sizeof(*state));
    return 0;
}
