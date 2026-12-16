/* Entry-only region. Result = exit PC, not the function result.
   Observes RAM; no register writeback or PC resumption.
   Stop before RET at 0x25ae3 (154339).
   Stop before RET at 0x25aee (154350).
   Stop before RET at 0x25b34 (154420).
   Initial table 285464, slots [4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] -> 0x15b45 (88901).
   Initial table 285464, slots [1, 33] -> 0x25b20 (154400).
   Initial table 285464, slots [0] -> 0x25b35 (154421).
   Initial table 285464, slots [2] -> 0x25b3b (154427).
   Initial table 285464, slots [3] -> 0x25b41 (154433).
   Initial table 285464, slots [5] -> 0x25b47 (154439).
   Other exits retain the actual transfer target. */
#include <stdint.h>
/* arg0: input machine register 6 */
/* arg1: input machine register 7 */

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


static inline uint64_t nirvana_sext32(uint64_t value) { return ((value & UINT64_C(4294967295)) ^ UINT64_C(2147483648)) - UINT64_C(2147483648); }
uint64_t nirvana_readable(uint64_t arg0, uint64_t arg1, uint8_t *memory, uint64_t base, uint64_t size) {
    struct nirvana_memory m = {memory, base, size};
    uint64_t address;
    uint8_t value4 = read8(arg0 + 9);
    uint8_t value5 = (uint64_t)value4 & 7;
    if (value5 != 5) {
        if (value5 != 6) {
            return 154339;
        }
        write8(arg0 + 9, (uint64_t)value4 ^ 2);
        return 154350;
    }
    uint32_t value3 = read8(arg0 + 8) - 5;
    uint64_t value0 = read64(arg1 + 144);
    if (33 < ((uint64_t)value3 & 255)) {
        return 88901;
    }
    uint64_t value1 = nirvana_sext32(read32(((uint64_t)value3 & 255) * 4 + 285464)) + 285464;
    switch ((uint64_t)value1) {
    case 0x25b20ULL: {
        address = arg0 + 16;
        break;
    }
    case 0x25b35ULL: {
        address = arg0 + 48;
        break;
    }
    case 0x25b3bULL: {
        address = arg0 + 32;
        break;
    }
    case 0x25b41ULL: {
        address = arg0 + 72;
        break;
    }
    case 0x25b47ULL: {
        address = arg0 + 120;
        break;
    }
    default: {
        return value1;
    }
    }
    write64(address, value0);
    write64(arg1 + 144, arg0);
    write8(arg0 + 9, (uint64_t)value4 & 199);
    return 154420;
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
