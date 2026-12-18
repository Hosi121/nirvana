/* Entry-only region. Result = exit PC, not the function result.
   Observes RAM; no register writeback or PC resumption.
   Start at 0x1b150 with live inputs after dispatch at 0x19cf1. The dispatcher is outside this region.
   Stop before shared continuation at 0x1b0e3 (110819).
   Stop before shared continuation at 0x1b144 (110916).
   Stop before shared continuation at 0x1bab8 (113336).
   Initial table 152600, slots [0] -> 0x1b150 (110928).
   Other exits retain the actual transfer target. */
#include <stdint.h>
/* Input roles inferred from the byte refill and cursor updates. */
/* bit_state: input machine register 3 */
/* input_stream: input machine register 10 */

#include <stdlib.h>
struct nirvana_memory { uint8_t *bytes; uint64_t base, size; };
static inline uint64_t nirvana_offset(struct nirvana_memory *m, uint64_t address, uint64_t width) {
    if (width == 0 || address > UINT64_MAX - (width - 1) || address < m->base || width > m->size || address - m->base > m->size - width) abort();
    return address - m->base;
}
static inline uint64_t nirvana_load(struct nirvana_memory *m, uint64_t address, unsigned width) {
    uint64_t offset = nirvana_offset(m, address, width), value = 0;
    for (unsigned i = 0; i < width; ++i) value |= (uint64_t)m->bytes[offset + i] << (i * 8);
    return value;
}
static inline void nirvana_store(struct nirvana_memory *m, uint64_t address, unsigned width, uint64_t value) {
    uint64_t offset = nirvana_offset(m, address, width);
    for (unsigned i = 0; i < width; ++i) m->bytes[offset + i] = (uint8_t)(value >> (i * 8));
}

/* Views retain checked guest-memory accesses and may overlap or alias. */
struct nirvana_view { uint64_t address; };
static inline struct nirvana_view nirvana_view_index(struct nirvana_view base, uint64_t index, uint64_t stride, uint64_t offset) {
    struct nirvana_view result = {base.address + offset + index * stride};
    return result;
}
static inline uint64_t nirvana_view_load(struct nirvana_memory *m, struct nirvana_view view, unsigned width) {
    return nirvana_load(m, view.address, width);
}
static inline void nirvana_view_store(struct nirvana_memory *m, struct nirvana_view view, unsigned width, uint64_t value) {
    nirvana_store(m, view.address, width, value);
}

static inline struct nirvana_view nirvana_location_address(uint64_t address) {
    struct nirvana_view result = {address}; return result;
}
static inline struct nirvana_view nirvana_location_view(struct nirvana_view view) { return view; }
#define NIRVANA_LOCATION(location) _Generic((location), struct nirvana_view: nirvana_location_view, default: nirvana_location_address)((location))
#define read8(location) nirvana_view_load(&m, NIRVANA_LOCATION(location), 1)
#define read16(location) nirvana_view_load(&m, NIRVANA_LOCATION(location), 2)
#define read32(location) nirvana_view_load(&m, NIRVANA_LOCATION(location), 4)
#define read64(location) nirvana_view_load(&m, NIRVANA_LOCATION(location), 8)
#define write8(location, value) nirvana_view_store(&m, NIRVANA_LOCATION(location), 1, (value))
#define write16(location, value) nirvana_view_store(&m, NIRVANA_LOCATION(location), 2, (value))
#define write32(location, value) nirvana_view_store(&m, NIRVANA_LOCATION(location), 4, (value))
#define write64(location, value) nirvana_view_store(&m, NIRVANA_LOCATION(location), 8, (value))
#define element(base, index, stride) nirvana_view_index(NIRVANA_LOCATION(base), (index), (stride), UINT64_C(0))
#define field(base, offset) nirvana_view_index(NIRVANA_LOCATION(base), UINT64_C(0), UINT64_C(1), (offset))


static inline int32_t nirvana_signed32(uint64_t value) { return (int32_t)((int64_t)(value & UINT64_C(2147483647)) - (int64_t)(value & UINT64_C(2147483648))); }
uint64_t nirvana_readable(uint64_t bit_state, uint64_t input_stream, uint8_t *memory, uint64_t base, uint64_t size) {
    struct nirvana_memory m = {memory, base, size};
    uint32_t bit_buffer;
    uint32_t buffered_bits = read32(bit_state + 36);
    write32(bit_state + 8, 11);
    while (nirvana_signed32(buffered_bits) <= 7) {
        uint32_t input_remaining = read32(input_stream + 8);
        if (input_remaining == 0) {
            return UINT64_C(0x1bab8);
        }
        uint64_t input_cursor = read64(input_stream);
        bit_buffer = read32(bit_state + 32);
        buffered_bits += (uint64_t)8;
        uint8_t input_byte = read8(input_cursor);
        write32(bit_state + 36, buffered_bits);
        write32(bit_state + 32, input_byte | (((uint64_t)bit_buffer << 8) & UINT64_C(0xffffffff)));
        uint64_t consumed_low_addr = input_stream + 12;
        uint32_t consumed_low = read32(consumed_low_addr) + 1;
        write32(consumed_low_addr, consumed_low);
        write64(input_stream, input_cursor + 1);
        write32(input_stream + 8, (uint64_t)input_remaining - 1);
        if (consumed_low == 0) {
            uint64_t consumed_high_addr = input_stream + 16;
            uint32_t consumed_high = read32(consumed_high_addr);
            write32(consumed_high_addr, (uint64_t)consumed_high + 1);
        }
    }
    bit_buffer = read32(bit_state + 32);
    buffered_bits -= (uint64_t)8;
    write32(bit_state + 36, buffered_bits);
    if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'Z') {
        return UINT64_C(0x1b144);
    }
    return UINT64_C(0x1b0e3);
}

#undef read8
#undef read16
#undef read32
#undef read64
#undef write8
#undef write16
#undef write32
#undef write64
#undef element
#undef field
#undef NIRVANA_LOCATION
