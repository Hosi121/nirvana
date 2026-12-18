/* Capture a real libyaml decoder call without using a host file, callback,
 * or allocation in the guest. The raw buffer already contains the input. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "yaml.h"

YAML_DECLARE(int) yaml_parser_update_buffer(yaml_parser_t *, size_t);

enum { RAW = 1024, OUTPUT = 1280, IMAGE = 2048 };
static yaml_parser_t parser;
static unsigned char raw[OUTPUT - RAW], output[IMAGE - OUTPUT], image[IMAGE];
static uint64_t base;

static int unexpected(void *data, unsigned char *buffer, size_t size, size_t *read) {
    (void)data;
    (void)buffer;
    (void)size;
    (void)read;
    abort();
}

static void address(size_t field, uint64_t value) {
    memcpy(image + field, &value, sizeof(value));
}

static void snapshot(void) {
    memcpy(image, &parser, sizeof(parser));
    /* Only the non-nullness of this callback is tested. */
    address(offsetof(yaml_parser_t, read_handler), 1);
    /* The test looks up the actual error string in the pinned ELF. */
    address(offsetof(yaml_parser_t, problem), 0);
#define POINTER(field, offset, bytes) \
    address(offsetof(yaml_parser_t, field), base + (offset) + (parser.field - (bytes)))
    POINTER(raw_buffer.start, RAW, raw);
    POINTER(raw_buffer.pointer, RAW, raw);
    POINTER(raw_buffer.last, RAW, raw);
    POINTER(raw_buffer.end, RAW, raw);
    POINTER(buffer.start, OUTPUT, output);
    POINTER(buffer.pointer, OUTPUT, output);
    POINTER(buffer.last, OUTPUT, output);
    POINTER(buffer.end, OUTPUT, output);
#undef POINTER
    memcpy(image + RAW, raw, sizeof(raw));
    memcpy(image + OUTPUT, output, sizeof(output));
    assert(fwrite(image, sizeof(image), 1, stdout) == 1);
}

int main(void) {
    _Static_assert(sizeof(parser) <= RAW && sizeof(void *) == 8, "parser layout");
    uint64_t args[8];
    assert(fread(args, sizeof(args), 1, stdin) == 1);
    base = args[0];
    assert(args[1] <= 3 && args[2] <= 1 && args[3] <= INT64_MAX);
    assert(args[4] <= 4 && args[5] < sizeof(raw) && args[6] <= 2 && args[7] <= 5);
    memset(raw, 0x57, sizeof(raw));
    memset(output, 0xa5, sizeof(output));
    assert(fread(raw, 1, args[5], stdin) == args[5]);
    parser.read_handler = unexpected;
    parser.encoding = (yaml_encoding_t)args[1];
    parser.eof = (int)args[2];
    parser.offset = args[3];
    parser.raw_buffer.start = parser.raw_buffer.pointer = raw;
    parser.raw_buffer.last = raw + args[5];
    parser.raw_buffer.end = raw + sizeof(raw);
    parser.buffer.start = output;
    parser.buffer.pointer = output + args[7];
    parser.buffer.last = parser.buffer.pointer + args[6];
    parser.buffer.end = output + sizeof(output);
    parser.unread = args[6];
    memset(parser.buffer.pointer, 'q', parser.unread);
    snapshot();
    int ok = yaml_parser_update_buffer(&parser, args[4]);
    assert(ok ? !parser.error && !parser.problem : parser.error == YAML_READER_ERROR && parser.problem);
    snapshot();
    char message[64] = {0};
    if (!ok) {
        size_t length = strlen(parser.problem);
        assert(length < sizeof(message));
        memcpy(message, parser.problem, length);
    }
    uint64_t result[] = {(uint64_t)ok, offsetof(yaml_parser_t, problem),
        parser.buffer.last - output, parser.unread, parser.offset};
    return fwrite(result, sizeof(result), 1, stdout) != 1 ||
           fwrite(message, sizeof(message), 1, stdout) != 1;
}
