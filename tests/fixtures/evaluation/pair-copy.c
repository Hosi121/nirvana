#include "../fixture.h"
#include <string.h>

uint64_t fixture(uint64_t state[4]) {
    memcpy(state, state + 2, 2 * sizeof(*state));
    return state[0];
}
