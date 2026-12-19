/* Run a single real inflate(Z_FINISH) call. All state storage is zeroed
 * before initialization. Rebase the frame only in the copies sent to the
 * guest. Stop if a sample would need a sliding-window allocation. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "zutil.h"
#include "inftrees.h"
#include "inflate.h"

struct frame {
    z_stream stream;
    struct inflate_state state;
    unsigned char input[2048], output[1024];
};
static struct frame f;
static unsigned char image[sizeof(f)];
static uint64_t base;
static unsigned allocated;

static voidpf alloc_state(voidpf opaque, uInt n, uInt size) {
    assert(!opaque && !allocated && (size_t)n * size == sizeof(f.state));
    ++allocated;
    return &f.state;
}
static void free_state(voidpf opaque, voidpf p) {
    assert(!opaque && allocated == 1 && p == &f.state);
    --allocated;
}
static void pointer(size_t field, uint64_t addr) {
    memcpy(image + field, &addr, sizeof(addr));
}

static uint64_t table(const code *p, uint64_t fixed) {
    uintptr_t delta = (uintptr_t)p - (uintptr_t)&f.state.codes[0];
    if (delta <= sizeof(f.state.codes))
        return base + offsetof(struct frame, state.codes) + delta;
    /* Verify the actual fixed table bytes against the pinned ELF as well. */
    assert(fixed && f.state.lenbits == 9 && f.state.distbits == 5);
    return fixed;
}

static void snapshot(void) {
    assert(f.state.strm == &f.stream && f.state.window == NULL);
    memcpy(image, &f, sizeof(f));
#define ADDRESS(member, addr) pointer(offsetof(struct frame, member), (addr))
    ADDRESS(stream.next_in, base + offsetof(struct frame, input) + (f.stream.next_in - f.input));
    ADDRESS(stream.next_out, base + offsetof(struct frame, output) + (f.stream.next_out - f.output));
    ADDRESS(stream.state, base + offsetof(struct frame, state));
    /* The two callback addresses are only tested for non-null. Guest
     * execution must never try to use either of these placeholders. */
    ADDRESS(stream.zalloc, 1);
    ADDRESS(stream.zfree, 2);
    ADDRESS(stream.msg, 0);
    ADDRESS(state.strm, base);
    ADDRESS(state.lencode, table(f.state.lencode, 0x244c0));
    ADDRESS(state.distcode, table(f.state.distcode, 0x24440));
    ADDRESS(state.next, table(f.state.next, 0));
    assert(fwrite(image, sizeof(image), 1, stdout) == 1);
}

int main(void) {
    _Static_assert(sizeof(z_stream) == 112 && sizeof(void *) == 8, "guest layout");
    uint64_t args[5];
    assert(fread(args, sizeof(args), 1, stdin) == 1);
    base = args[0];
    assert(args[1] < 3 && args[2] < 5 && args[3] <= sizeof(f.output) && args[4] <= sizeof(f.output));
    int window = args[1] == 0 ? -15 : args[1] == 1 ? 15 : 31;
    unsigned kind = args[2], n = args[3];
    unsigned char plain[sizeof(f.output)];
    assert(fread(plain, 1, n, stdin) == n);
    if (kind) {
        z_stream src = {0};
        int strategy = kind == 2 ? Z_HUFFMAN_ONLY : Z_FIXED;
        assert(deflateInit2(&src, 6, Z_DEFLATED, window, 8, strategy) == Z_OK);
        src.next_in = plain;
        src.avail_in = n;
        src.next_out = f.input;
        src.avail_out = sizeof(f.input);
        assert(deflate(&src, Z_FINISH) == Z_STREAM_END && src.avail_in == 0);
        f.stream.avail_in = src.total_out;
        if (kind == 3) {
            assert(window > 0 && src.total_out >= 8);
            f.input[src.total_out - (window == 31 ? 8 : 4)] ^= 1;
        }
        if (kind == 4) {
            assert(window == 31);
            f.input[src.total_out - 4] ^= 1;
        }
        assert(deflateEnd(&src) == Z_OK);
    } else {
        memcpy(f.input, plain, n);
        f.stream.avail_in = n;
    }
    f.stream.zalloc = alloc_state;
    f.stream.zfree = free_state;
    assert(inflateInit2(&f.stream, window) == Z_OK);
    f.stream.next_in = f.input;
    f.stream.next_out = f.output;
    f.stream.avail_out = args[4];
    memset(f.output, 0xcd, sizeof(f.output));
    uint64_t size = sizeof(f);
    assert(fwrite(&size, sizeof(size), 1, stdout) == 1);
    snapshot();
    int result = inflate(&f.stream, Z_FINISH);
    if (kind) {
        assert(result == (kind < 3 ? Z_STREAM_END : Z_DATA_ERROR));
        assert(f.stream.total_out == n && memcmp(plain, f.output, n) == 0);
    }
    snapshot();
    int fixed = table(f.state.lencode, 1) == 1;
    uint64_t header[] = {(uint32_t)result, fixed};
    assert(fwrite(header, sizeof(header), 1, stdout) == 1);
    if (fixed) {
        assert(table(f.state.distcode, 1) == 1);
        assert(fwrite(f.state.lencode, sizeof(code), 512, stdout) == 512);
        assert(fwrite(f.state.distcode, sizeof(code), 32, stdout) == 32);
    }
    if (f.stream.msg) assert(fwrite(f.stream.msg, strlen(f.stream.msg) + 1, 1, stdout) == 1);
    assert(inflateEnd(&f.stream) == Z_OK && !allocated);
    return 0;
}
