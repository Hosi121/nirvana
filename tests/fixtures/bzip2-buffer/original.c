/* Link against the pinned original library. Interpose only on its allocations. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bzlib.h"

static unsigned calls, releases, fail_at;
void *__real_malloc(size_t);
void __real_free(void *);
void *__wrap_malloc(size_t n) {
    if (++calls == fail_at) return NULL;
    return __real_malloc(n);
}
void __wrap_free(void *p) {
    if (p) ++releases;
    __real_free(p);
}

int main(void) {
    unsigned a[4];
    char src[2048], dst[1040];
    if (fread(a, sizeof a, 1, stdin) != 1) return 1;
    size_t n = fread(src, 1, sizeof src, stdin);
    if (!feof(stdin) || a[0] > sizeof dst - 16) return 1;
    unsigned len = a[0];
    fail_at = a[3];
    memset(dst, 0xa5, sizeof dst);
    int ret = BZ2_bzBuffToBuffDecompress(dst + 8, &len, src, (unsigned)n,
                                        (int)a[1], (int)a[2]);
    unsigned result[] = {(unsigned)ret, len, calls, releases};
    if (fwrite(result, sizeof result, 1, stdout) != 1) return 1;
    return fwrite(dst, sizeof dst, 1, stdout) != 1;
}
