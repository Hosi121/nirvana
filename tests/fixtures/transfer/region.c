#include "region.h"
#include <stdio.h>

int main(void) {
    static uint8_t memory[RAM_SIZE];
    uint64_t r[80];
    if (fread(r, sizeof(r), 1, stdin) != 1 ||
        fread(memory, 1, sizeof(memory), stdin) != sizeof(memory)) {
        return 1;
    }
    struct nirvana_result result = nirvana_readable(ARGS memory, RAM_BASE, RAM_SIZE);
    uint64_t header[] = {result.pc, result.returned, result.rax};
    return fwrite(header, sizeof(header), 1, stdout) != 1 ||
        fwrite(memory, 1, sizeof(memory), stdout) != sizeof(memory);
}
