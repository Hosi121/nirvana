/* Observe all writes, including partially built trees on a size error.
 * Translate the host table pointer to an entry count at the ABI boundary. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "zutil.h"
#include "inftrees.h"

int main(void) {
    _Static_assert(sizeof(code) == 4 && sizeof(unsigned short) == 2, "zlib table layout");
    uint64_t header[3];
    unsigned short lengths[288] = {0}, work[288];
    code table[ENOUGH];
    memset(work, 0xa5, sizeof(work));
    memset(table, 0xa5, sizeof(table));
    if (fread(header, sizeof(header), 1, stdin) != 1 || header[0] > DISTS ||
        header[1] > 288 || (header[0] == CODES && header[1] > 19) ||
        (header[0] == DISTS && header[1] > 32) || header[2] > 15 ||
        fread(lengths, sizeof(*lengths), header[1], stdin) != header[1]) {
        return 1;
    }
    for (size_t i = 0; i < header[1]; ++i) {
        if (lengths[i] > (header[0] == CODES ? 7 : 15)) return 1;
    }
    unsigned bits = (unsigned)header[2];
    code *next = table;
    int result = inflate_table((codetype)header[0], lengths, (unsigned)header[1],
                               &next, &bits, work);
    uint64_t answer[] = {(uint32_t)result, bits, (uint64_t)(next - table)};
    return fwrite(answer, sizeof(answer), 1, stdout) != 1 ||
        fwrite(work, sizeof(work), 1, stdout) != 1 ||
        fwrite(table, sizeof(table), 1, stdout) != 1;
}
