/* The original call gets a host buffer and never sees a guest pointer. */
#include <stdint.h>
#include <stdio.h>
#include "zlib.h"

int main(void) {
    uint64_t args[3];
    unsigned char data[11105];
    if (fread(args, sizeof(*args), 3, stdin) != 3 || args[1] > sizeof(data) ||
        (args[2] && args[1]) || fread(data, 1, args[1], stdin) != args[1]) {
        return 1;
    }
    uint64_t answer = adler32_z(args[0], args[2] ? Z_NULL : data, args[1]);
    return fwrite(&answer, sizeof(answer), 1, stdout) != 1;
}
