#define main nv_standalone_entry
#include "resumable.h"
#undef main

#ifdef FREE_PC
/* A release is an observable guest address, never a pointer to free on
 * the host. Service only the known import with the model's caller clobbers. */
static void release(struct nv_module *s) {
    if (setjmp(s->jump)) abort();
    nv_posix_finish(s, 0, 0, 0);
    s->pc = nv_read(s, s->r[4], 8);
    s->r[4] += 8;
}
#endif

int main(void) {
    struct nv_module *s = nv_create();
    uint64_t budget, quantum;
    if (!s || fread(&budget, sizeof(budget), 1, stdin) != 1 ||
        fread(&quantum, sizeof(quantum), 1, stdin) != 1 ||
        !budget || budget > NV_INSTRUCTION_LIMIT || quantum > 1 ||
        fread(s->r, sizeof(s->r), 1, stdin) != 1 ||
        fread(s->memory, 1, s->size, stdin) != s->size) {
        return 1;
    }
    uint64_t freed[8], count = 0;
    unsigned status;
    do {
        /* With a one-instruction budget, observe the actual PC before
         * every resume. Only these PCs and the final state leave the guest.
         * No address or register is restored from the reference trace. */
        uint64_t started = s->started;
        if (quantum && fwrite(&s->pc, sizeof(s->pc), 1, stdout) != 1) return 3;
        s->instructions_left = quantum ? 1 : budget;
        status = nv_run(s);
#ifdef FREE_PC
        while (status == 5) {
            if (count == 8 || s->pc != FREE_PC) return 2;
            freed[count++] = s->r[7];
            release(s);
            status = nv_run(s);
        }
#endif
        if (quantum && (s->started != started + 1 || s->instructions_left != 0)) return 4;
    } while (quantum && status == 4 && s->started < budget);
    uint64_t header[] = {status, s->pc, s->started, s->instructions_left, s->imports_left, count};
    int error = fwrite(header, sizeof(header), 1, stdout) != 1 ||
        (count && fwrite(freed, sizeof(*freed), count, stdout) != count) ||
        fwrite(s->r, sizeof(s->r), 1, stdout) != 1 ||
        fwrite(s->memory, 1, s->size, stdout) != s->size;
    free(s->memory);
    free(s);
    return error;
}
