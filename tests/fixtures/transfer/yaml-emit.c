/* Execute the queue and scalar analysis up to the state dispatcher.
 * Include the pinned emitter so the reference calls the real static
 * helpers. The state transition is outside the projected entry region. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "src/emitter.c"

enum { EVENT = 512, QUEUE = 768, TEXT = 1536, SIZE = 2048 };
static unsigned char image[SIZE];
static uint64_t base;
static yaml_event_t event, queue[4];
static yaml_emitter_t em;

static void pointer(size_t field, size_t offset) {
    uint64_t address = base + offset;
    memcpy(image + field, &address, sizeof(address));
}

static void snapshot(void) {
    memcpy(image, &em, sizeof(em));
    memcpy(image + EVENT, &event, sizeof(event));
    memcpy(image + QUEUE, queue, sizeof(queue));
#define MEMBER(f) offsetof(yaml_emitter_t, f)
    pointer(MEMBER(events.start), QUEUE);
    pointer(MEMBER(events.head), QUEUE);
    pointer(MEMBER(events.end), QUEUE + sizeof(queue));
    pointer(MEMBER(events.tail), QUEUE + (em.events.tail - queue) * sizeof(event));
    if (event.type == YAML_SCALAR_EVENT) {
        size_t field = offsetof(yaml_event_t, data.scalar.value);
        pointer(EVENT + field, TEXT);
        if (em.events.tail != queue) {
            assert(queue[0].data.scalar.value == event.data.scalar.value);
            pointer(QUEUE + field, TEXT);
        }
        if (em.scalar_data.value) {
            assert(em.scalar_data.value == event.data.scalar.value);
            pointer(MEMBER(scalar_data.value), TEXT);
        }
    }
    assert(fwrite(image, sizeof(image), 1, stdout) == 1);
}

int main(void) {
    _Static_assert(sizeof(em) <= EVENT && sizeof(event) == 104, "emitter layout");
    _Static_assert(QUEUE + sizeof(queue) <= TEXT, "queue capacity");
    uint64_t args[5];
    assert(fread(args, sizeof(args), 1, stdin) == 1);
    base = args[0];
    size_t size = args[4];
    assert(args[1] <= YAML_EMIT_END_STATE && size < SIZE - TEXT);
    em.state = (yaml_emitter_state_t)args[1];
    em.unicode = args[2] != 0;
    em.events.start = em.events.head = em.events.tail = queue;
    em.events.end = queue + 4;
    memset(queue, 0xa5, sizeof(queue));
    /* Old classification bits must be overwritten, even on an empty string. */
    em.scalar_data.length = 0xfeed;
    em.scalar_data.multiline = 1;
    em.scalar_data.flow_plain_allowed = 1;
    em.scalar_data.block_plain_allowed = 1;
    em.scalar_data.single_quoted_allowed = 1;
    em.scalar_data.block_allowed = 1;
    switch (args[3]) {
    case YAML_SCALAR_EVENT:
        assert(fread(image + TEXT, 1, size, stdin) == size);
        assert(yaml_scalar_event_initialize(&event, NULL, NULL,
               image + TEXT, (int)size, 1, 1, YAML_PLAIN_SCALAR_STYLE));
        break;
    case YAML_DOCUMENT_START_EVENT:
        assert(yaml_document_start_event_initialize(&event, NULL, NULL, NULL, 1));
        break;
    case YAML_SEQUENCE_START_EVENT:
        assert(yaml_sequence_start_event_initialize(&event, NULL, NULL, 1, YAML_BLOCK_SEQUENCE_STYLE));
        break;
    case YAML_MAPPING_START_EVENT:
        assert(yaml_mapping_start_event_initialize(&event, NULL, NULL, 1, YAML_BLOCK_MAPPING_STYLE));
        break;
    default: return 1;
    }
    snapshot();
    if (event.type == YAML_SCALAR_EVENT) {
        yaml_emitter_t *p = &em;
        assert(ENQUEUE(p, p->events, event));
        assert(!yaml_emitter_need_more_events(p));
        assert(yaml_emitter_analyze_event(p, p->events.head));
    } else {
        /* An initial document or collection start only buffers the event. */
        assert(yaml_emitter_emit(&em, &event) == 1);
        assert(yaml_emitter_need_more_events(&em));
    }
    assert(em.events.head == queue && em.events.tail == queue + 1);
    snapshot();
    yaml_event_delete(&queue[0]);
    return 0;
}
