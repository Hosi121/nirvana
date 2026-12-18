/* The generated program stops before every import. Only these three guest
 * operations can run. No host pointer is returned to the guest. */
#define main nv_generated_main
#include "generated.c"
#undef main
#include <assert.h>

static uint64_t cursor, allocated[4], calls, releases, moves, fail_at;

static void service(struct nv_module *s) {
    if (setjmp(s->jump) != 0) abort();
    uint64_t result = 0, a = s->r[7];
    if (s->pc == MALLOC_PC) {
        assert(calls < 4);
        if (++calls != fail_at) {
            assert(a && cursor <= s->base + s->size && a <= s->base + s->size - cursor);
            result = allocated[calls - 1] = cursor;
            cursor += (a + 15) & ~UINT64_C(15);
        }
    } else if (s->pc == FREE_PC) {
        unsigned i = 0;
        while (i < calls && allocated[i] != a) ++i;
        assert(a != 0 && i < calls);
        allocated[i] = 0;
        ++releases;
    } else if (s->pc == MEMMOVE_PC) {
        uint64_t n = s->r[2];
        uint64_t src = nv_check(s, s->r[6], n, 1);
        uint64_t dst = nv_check(s, a, n, 2);
        memmove(s->memory + dst, s->memory + src, n);
        result = a;
        ++moves;
    } else {
        fprintf(stderr, "unknown import at %#llx\n", (unsigned long long)s->pc);
        abort();
    }
    nv_posix_finish(s, result, 0, 0);
    s->pc = nv_read(s, s->r[4], 8);
    s->r[4] += 8;
}

int main(void) {
    struct nv_module *s = nv_create();
    unsigned a[4];
    assert(s && fread(a, sizeof a, 1, stdin) == 1);
    uint64_t start = s->size, p = s->base + start;
    s->size += 1u << 20;
    s->memory = realloc(s->memory, s->size);
    assert(s->memory);
    memset(s->memory + start, 0xa5, 1u << 20);
    size_t n = fread(s->memory + start + 2048, 1, 2048, stdin);
    assert(feof(stdin));
    nv_write(s, p, 4, a[0]);
    s->r[7] = p + 136;
    s->r[6] = p;
    s->r[2] = p + 2048;
    s->r[1] = n;
    s->r[8] = a[1];
    s->r[9] = a[2];
    fail_at = a[3];
    cursor = (p + 4096 + 15) & ~UINT64_C(15);
    s->imports_left = 0;
    unsigned status;
    while ((status = nv_run(s)) == 5) {
        assert(calls + releases + moves < 4096);
        service(s);
    }
    uint64_t result[] = {status, s->pc, s->started, s->instructions_left, calls, releases, moves};
    assert(fwrite(result, sizeof result, 1, stdout) == 1);
    assert(fwrite(s->r, sizeof s->r, 1, stdout) == 1);
    assert(fwrite(s->memory, s->size, 1, stdout) == 1);
    free(s->memory);
    free(s);
}
