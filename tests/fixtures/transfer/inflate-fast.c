/* Invoke the original fast decoder with tables built by the same zlib.
 * The byte images retain all stream, state, history, input and output
 * bytes. No host pointer is dereferenced by generated guest code. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "zutil.h"
#include "inftrees.h"
#include "inflate.h"
#include "inffast.h"

struct frame {
    z_stream stream;
    struct inflate_state state;
    unsigned char input[512], output[1024], window[32768];
};
static struct frame f;
static unsigned char image[sizeof(f)];
static uint64_t base;

static void address(size_t field, uint64_t ptr) {
    memcpy(image + field, &ptr, sizeof(ptr));
}

static void snapshot(void) {
    memcpy(image, &f, sizeof(f));
#define REBASE(field, offset) address(offsetof(struct frame, field), base + (offset))
    REBASE(stream.state, offsetof(struct frame, state));
    REBASE(stream.next_in, offsetof(struct frame, input) + (f.stream.next_in - f.input));
    REBASE(stream.next_out, offsetof(struct frame, output) + (f.stream.next_out - f.output));
    REBASE(state.strm, 0);
    REBASE(state.lencode, offsetof(struct frame, state.codes));
    REBASE(state.distcode, offsetof(struct frame, state.codes) +
           (f.state.distcode - f.state.codes) * sizeof(code));
    REBASE(state.window, offsetof(struct frame, window));
    /* The Rust side checks the message bytes at these pinned ELF addresses. */
    if (f.stream.msg) {
        const char *msg = f.stream.msg;
        uint64_t addr = 0;
        if (!strcmp(msg, "invalid literal/length code")) addr = 0x210d2;
        if (!strcmp(msg, "invalid distance code")) addr = 0x210ee;
        if (!strcmp(msg, "invalid distance too far back")) addr = 0x21104;
        assert(addr);
        address(offsetof(struct frame, stream.msg), addr);
    }
    assert(fwrite(image, sizeof(image), 1, stdout) == 1);
}

/* A complete prefix tree with one symbol of each length 1..14 and
 * two of length 15. The latter force the longest input refills. */
static void deep_lengths(unsigned short *lengths, int n, int penultimate, int last) {
    memset(lengths, 0, n * sizeof(*lengths));
    for (int i = 0; i < 14; ++i) lengths[i] = i + 1;
    lengths[penultimate] = lengths[last] = 15;
}

static void tables(unsigned kind) {
    int nested = kind == 1;
    unsigned short lengths[288], work[288];
    code *table = f.state.codes;
    f.state.lenbits = nested ? 7 : 9;
    f.state.distbits = kind == 2 ? 6 : nested ? 1 : 5;
    for (int i = 0; i < 288; ++i)
        lengths[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
    if (kind == 2) deep_lengths(lengths, 288, 256, 284);
    f.state.lencode = table;
    assert(inflate_table(LENS, lengths, 288, &table, &f.state.lenbits, work) == 0);
    for (int i = 0; i < 32; ++i)
        lengths[i] = !nested ? 5 : i == 0 ? 1 : i == 1 ? 5 : 6;
    if (kind == 2) deep_lengths(lengths, 32, 28, 29);
    f.state.distcode = table;
    assert(inflate_table(DISTS, lengths, 32, &table, &f.state.distbits, work) == 0);
}

int main(void) {
    _Static_assert(sizeof(f) < 49152 && sizeof(void *) == 8, "guest layout");
    uint64_t header[10];
    assert(fread(header, sizeof(header), 1, stdin) == 1);
    base = header[0];
    uint64_t input = header[1], output = header[2], prefix = header[3];
    assert(input >= 6 && input <= sizeof(f.input));
    assert(output >= 258 && output <= sizeof(f.output) && prefix <= sizeof(f.output) - output);
    assert(header[4] < 8 && header[5] < (1u << header[4]));
    assert(header[6] <= sizeof(f.window) && header[7] < sizeof(f.window));
    assert(fread(f.input, 1, input, stdin) == input);
    memset(f.output, 0xa5, sizeof(f.output));
    for (size_t i = 0; i < prefix; ++i)
        f.output[i] = (unsigned char)(i * 13 + 37);
    for (size_t i = 0; i < sizeof(f.window); ++i)
        f.window[i] = (unsigned char)(i * 7 + 19 + (i >> 8));
    z_streamp s = &f.stream;
    s->next_in = f.input;
    s->avail_in = (unsigned)input;
    s->next_out = f.output + prefix;
    s->avail_out = (unsigned)output;
    s->state = (struct internal_state *)&f.state;
    f.state.strm = s;
    f.state.mode = LEN;
    f.state.bits = (unsigned)header[4];
    f.state.hold = header[5];
    f.state.wbits = 15;
    f.state.wsize = sizeof(f.window);
    f.state.whave = (unsigned)header[6];
    f.state.wnext = (unsigned)header[7];
    f.state.window = f.window;
    /* All window bytes, including those beyond whave, are initialized.
     * Permit the internal-state control only in its exact bounded fixture. */
    assert(header[9] == 1 || (header[9] == 0 && header[6] == 6 && header[7] == 6));
    f.state.sane = (int)header[9];
    assert(header[8] <= 2);
    tables((unsigned)header[8]);
    snapshot();
    inflate_fast(s, (unsigned)(output + prefix));
    snapshot();
    assert(f.state.mode == LEN || f.state.mode == TYPE || f.state.mode == BAD);
    uint64_t result[] = {
        f.state.mode == LEN ? 0 : f.state.mode == TYPE ? 1 : 2,
        s->next_in - f.input, s->next_out - f.output - prefix
    };
    assert(fwrite(result, sizeof(result), 1, stdout) == 1);
    return 0;
}
