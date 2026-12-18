/* Exercise the queue fast path with tokens produced by the pinned scanner.
 * Only serialize the fields consulted by this path. Host addresses are
 * translated to addresses within the guest image before transfer. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "yaml.h"

YAML_DECLARE(int) yaml_parser_fetch_more_tokens(yaml_parser_t *);

enum { QUEUE = 1024, OUTPUT = 1200, STRINGS = 1344, IMAGE = 2048 };
static unsigned char before[IMAGE], after[IMAGE];
static uint64_t base;

static void address(unsigned char *image, size_t field, size_t offset) {
    uint64_t value = base + offset;
    memcpy(image + field, &value, sizeof(value));
}

static void copy_text(size_t field, const yaml_char_t *text, size_t offset) {
    assert(text);
    size_t n = strlen((const char *)text) + 1;
    assert(n <= 256 && offset + n <= IMAGE);
    memcpy(before + offset, text, n);
    address(before, QUEUE + field, offset);
}

#define COPY(f, index) \
    copy_text(offsetof(yaml_token_t, data.f), t->data.f, STRINGS + (index) * 256)

static void queued_token(const yaml_token_t *t) {
    memcpy(before + QUEUE, t, sizeof(*t));
    switch (t->type) {
    case YAML_TAG_DIRECTIVE_TOKEN:
        COPY(tag_directive.handle, 0);
        COPY(tag_directive.prefix, 1);
        break;
    case YAML_TAG_TOKEN:
        COPY(tag.handle, 0);
        COPY(tag.suffix, 1);
        break;
    case YAML_ALIAS_TOKEN: COPY(alias.value, 0); break;
    case YAML_ANCHOR_TOKEN: COPY(anchor.value, 0); break;
    case YAML_SCALAR_TOKEN: COPY(scalar.value, 0); break;
    default: break;
    }
}

static void parser_fields(unsigned char *image, const yaml_parser_t *p,
                          size_t head) {
#define FIELD(f) memcpy(image + offsetof(yaml_parser_t, f), &p->f, sizeof(p->f))
    FIELD(error);
    FIELD(stream_end_produced);
    FIELD(tokens_parsed);
    FIELD(token_available);
    address(image, offsetof(yaml_parser_t, tokens.head), head);
}

static void observe(yaml_parser_t *p) {
    yaml_token_t token;
    yaml_token_t *head = p->tokens.head;
    uint64_t stop = p->stream_end_produced ? 1 : p->error ? 2 : 0;
    memset(before, 0xa5, IMAGE);
    memset(&token, 0xa5, sizeof(token));
    parser_fields(before, p, QUEUE);
    if (!stop) {
        assert(p->token_available && head < p->tokens.tail);
        queued_token(head);
    }
    memcpy(after, before, IMAGE);
    int answer = yaml_parser_scan(p, &token);
    assert(answer == 1 && p->tokens.head == head + (stop ? 0 : 1));
    parser_fields(after, p, QUEUE + (stop ? 0 : sizeof(*head)));
    if (stop) {
        assert(token.type == YAML_NO_TOKEN);
        memcpy(after + OUTPUT, &token, sizeof(token));
    } else {
        assert(memcmp(&token, head, sizeof(token)) == 0);
        memcpy(after + OUTPUT, before + QUEUE, sizeof(token));
    }
    uint64_t record[] = { token.type, stop, answer };
    assert(fwrite(record, sizeof(record), 1, stdout) == 1);
    assert(fwrite(before, IMAGE, 1, stdout) == 1);
    assert(fwrite(after, IMAGE, 1, stdout) == 1);
    yaml_token_delete(&token);
}

static void scan(const char *input, int expect_error) {
    yaml_parser_t parser;
    assert(yaml_parser_initialize(&parser));
    yaml_parser_set_input_string(&parser, (const unsigned char *)input, strlen(input));
    while (!parser.stream_end_produced && yaml_parser_fetch_more_tokens(&parser))
        observe(&parser);
    assert((parser.error != YAML_NO_ERROR) == expect_error);
    assert(parser.stream_end_produced || parser.error == YAML_SCANNER_ERROR);
    observe(&parser);
    yaml_parser_delete(&parser);
}

int main(void) {
    _Static_assert(sizeof(yaml_parser_t) <= QUEUE, "parser overlaps queue");
    _Static_assert(sizeof(yaml_token_t) == 80, "unexpected token representation");
    assert(fread(&base, sizeof(base), 1, stdin) == 1);
    scan("%YAML 1.1\n%TAG !y! tag:yaml.org,2002:\n---\n"
         "mapping:\n  - &name !y!str abc\n  - *name\n"
         "  - [1, 2, {key: val}]\n...\n", 0);
    scan("key: \"unterminated", 1);
    return 0;
}
