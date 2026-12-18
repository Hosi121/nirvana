/* Construct real events with the pinned public API. Rebase their pointer
 * fields into a separate guest image. Observe the original free order. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "yaml.h"

static unsigned char image[2048];
static uint64_t base, released[8];
static size_t next = 256, owners, count;
static struct { const void *host; uint64_t guest; } owner[8];
static int tracing;

void __real_free(void *ptr);
void __wrap_free(void *ptr) {
    if (tracing) {
        size_t i = 0;
        while (i < owners && owner[i].host != ptr) ++i;
        assert(ptr && i < owners && count < 8);
        released[count++] = owner[i].guest;
        owner[i].host = NULL;
    }
    __real_free(ptr);
}

static void address(size_t field, uint64_t target) {
    assert(field <= sizeof(image) - sizeof(target));
    memcpy(image + field, &target, sizeof(target));
}

static size_t relocate(size_t field, const void *host, size_t bytes) {
    if (!host) {
        address(field, 0);
        return 0;
    }
    size_t pos = next;
    assert(owners < 8 && bytes && pos < sizeof(image) && bytes <= sizeof(image) - pos);
    owner[owners].host = host;
    owner[owners++].guest = base + pos;
    address(field, base + pos);
    memcpy(image + pos, host, bytes);
    next = (pos + bytes + 15) & ~(size_t)15;
    return pos;
}

static void string_field(size_t field, const yaml_char_t *p) {
    relocate(field, p, p ? strlen((const char *)p) + 1 : 0);
}

#define FIELD(f) offsetof(yaml_event_t, data.f)
#define STRING(f) string_field(FIELD(f), e->data.f)

static void snapshot(const yaml_event_t *e) {
    assert(sizeof(*e) < 256);
    memset(image, 0xa5, sizeof(image));
    memcpy(image, e, sizeof(*e));
    switch (e->type) {
    case YAML_DOCUMENT_START_EVENT: {
        relocate(FIELD(document_start.version_directive), e->data.document_start.version_directive,
                 sizeof(yaml_version_directive_t));
        const yaml_tag_directive_t *tags = e->data.document_start.tag_directives.start;
        size_t n = tags ? (size_t)(e->data.document_start.tag_directives.end - tags) : 0;
        size_t pos = relocate(FIELD(document_start.tag_directives.start), tags, n * sizeof(*tags));
        address(FIELD(document_start.tag_directives.end), tags ? base + pos + n * sizeof(*tags) : 0);
        for (size_t i = 0; i < n; ++i, pos += sizeof(*tags)) {
            string_field(pos + offsetof(yaml_tag_directive_t, handle), tags[i].handle);
            string_field(pos + offsetof(yaml_tag_directive_t, prefix), tags[i].prefix);
        }
        break;
    }
    case YAML_ALIAS_EVENT:
        STRING(alias.anchor);
        break;
    case YAML_SCALAR_EVENT:
        STRING(scalar.anchor);
        STRING(scalar.tag);
        relocate(FIELD(scalar.value), e->data.scalar.value, e->data.scalar.length + 1);
        break;
    case YAML_SEQUENCE_START_EVENT:
        STRING(sequence_start.anchor);
        STRING(sequence_start.tag);
        break;
    case YAML_MAPPING_START_EVENT:
        STRING(mapping_start.anchor);
        STRING(mapping_start.tag);
        break;
    default:
        break;
    }
}

static int init(yaml_event_t *e, yaml_event_type_t type, unsigned variant) {
    yaml_char_t id[] = "abc", label[] = "!type", value[] = "one\0two";
    yaml_char_t *anchor = (variant & 1) ? id : NULL;
    yaml_char_t *tag = (variant & 2) ? label : NULL;
    yaml_version_directive_t version = {1, 1};
    yaml_tag_directive_t tags[3] = {
        {(yaml_char_t *)"!a!", (yaml_char_t *)"tag:alpha,"},
        {(yaml_char_t *)"!b!", (yaml_char_t *)"tag:beta,"},
        {(yaml_char_t *)"!c!", (yaml_char_t *)"tag:gamma,"}
    };
    switch (type) {
    case YAML_STREAM_START_EVENT: return yaml_stream_start_event_initialize(e, YAML_UTF8_ENCODING);
    case YAML_STREAM_END_EVENT: return yaml_stream_end_event_initialize(e);
    case YAML_DOCUMENT_START_EVENT:
        assert(variant < 8);
        return yaml_document_start_event_initialize(e, variant & 1 ? &version : NULL,
                                                    tags, tags + (variant >> 1), 0);
    case YAML_DOCUMENT_END_EVENT: return yaml_document_end_event_initialize(e, 1);
    case YAML_ALIAS_EVENT: return yaml_alias_event_initialize(e, id);
    case YAML_SCALAR_EVENT:
        return yaml_scalar_event_initialize(e, anchor, tag, value, 7, !tag, !tag, YAML_PLAIN_SCALAR_STYLE);
    case YAML_SEQUENCE_START_EVENT:
        return yaml_sequence_start_event_initialize(e, anchor, tag, !tag, YAML_BLOCK_SEQUENCE_STYLE);
    case YAML_SEQUENCE_END_EVENT: return yaml_sequence_end_event_initialize(e);
    case YAML_MAPPING_START_EVENT:
        return yaml_mapping_start_event_initialize(e, anchor, tag, !tag, YAML_FLOW_MAPPING_STYLE);
    case YAML_MAPPING_END_EVENT: return yaml_mapping_end_event_initialize(e);
    default: return 0;
    }
}

int main(void) {
    _Static_assert(sizeof(void *) == sizeof(uint64_t), "64-bit pointers required");
    uint64_t input[3];
    if (fread(input, sizeof(input), 1, stdin) != 1) return 1;
    base = input[0];
    yaml_event_t event = {0};
    assert(init(&event, (yaml_event_type_t)input[1], (unsigned)input[2]));
    assert(event.type == input[1]);
    event.start_mark.index = 13;
    event.end_mark.column = 42;
    snapshot(&event);
    tracing = 1;
    yaml_event_delete(&event);
    tracing = 0;
    assert(count == owners);
    uint64_t info[] = {sizeof(event), count};
    return fwrite(info, sizeof(info), 1, stdout) != 1 ||
        fwrite(released, sizeof(released), 1, stdout) != 1 ||
        fwrite(image, sizeof(image), 1, stdout) != 1 ||
        fwrite(&event, sizeof(event), 1, stdout) != 1;
}
