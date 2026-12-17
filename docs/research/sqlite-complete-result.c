/* Entry-only region. Result = exit PC and, only when returned is set, RAX before RET.
   Observes RAM; no register writeback or PC resumption.
   Stop before RET at 0x5d627 (382503).
   Stop before RET at 0x5d755 (382805).
   Stop before RET at 0x5da82 (383618).
   Initial table 1197476, slots [1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] -> 0x5d5e0 (382432).
   Initial table 1197476, slots [0, 5] -> 0x5d630 (382512).
   Initial table 1197476, slots [13] -> 0x5d668 (382568).
   Initial table 1197476, slots [11] -> 0x5d6c0 (382656).
   Initial table 1197476, slots [25] -> 0x5d708 (382728).
   Other exits retain the actual transfer target. */
#include <stdint.h>
/* arg0: input machine register 3 */
/* arg1: input machine register 4 */
/* arg2: input machine register 5 */
/* arg3: input machine register 7 */
/* arg4: input machine register 12 */
/* arg5: input machine register 13 */
/* arg6: input machine register 14 */
/* arg7: input machine register 15 */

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

struct nirvana_result { uint64_t pc, rax; int returned; };


static inline uint64_t nirvana_sext32(uint64_t value) { return ((value & UINT64_C(4294967295)) ^ UINT64_C(2147483648)) - UINT64_C(2147483648); }
struct nirvana_result nirvana_readable(uint64_t arg0, uint64_t arg1, uint64_t arg2, uint64_t arg3, uint64_t arg4, uint64_t arg5, uint64_t arg6, uint64_t arg7, uint8_t *memory, uint64_t base, uint64_t size) {
    struct nirvana_memory m = {memory, base, size};
    uint64_t value0;
    uint64_t value1;
    uint64_t value2;
    uint64_t value3;
    uint64_t value4;
    uint32_t value5;
    uint32_t value6;
    uint8_t state;
    uint8_t value8;
    uint8_t value9;
    uint8_t value10;
    uint8_t value11;
    uint8_t token;
    value8 = read8(arg3);
    if (value8 == 0) goto bb93;
    write64(arg1 - 8, arg7);
    write64(arg1 - 16, arg6);
    write64(arg1 - 24, arg5);
    write64(arg1 - 32, arg4);
    write64(arg1 - 40, arg2);
    write64(arg1 - 48, arg0);
    value1 = arg3;
    value0 = arg1 - 48;
    state = 0;
    for (;;) {
        value10 = read8(value1 + 1);
        if (value8 >= 60 && value8 <= 127) goto bb32;
        if (value8 <= 33 || value8 >= 128) goto bb39;
        value5 = value8 + UINT64_C(0xffffffde);
        if (25 < ((uint64_t)value5 & 255)) goto bb8;
        value2 = nirvana_sext32(read32(((uint64_t)value5 & 255) * 4 + 1197476)) + 1197476;
        if (value2 == 382432) goto bb8;
        if (value2 == 382512) goto bb12;
        if (value2 == 382568) goto bb17;
        if (value2 == 382656) goto bb24;
        if (value2 != 382728) break;
        value8 = value10;
        token = 0;
bb10:;
        state = read8((uint64_t)state * 8 + 1205248 + token);
        ++value1;
        if (value8 != 0) continue;
        goto bb11;
bb24:;
        value8 = value10;
        token = 2;
        if (value10 != 45) goto bb10;
        for (;;) {
            value8 = read8(value1);
            if (value8 == 0) goto bb11;
            if (value8 == 10) break;
            ++value1;
        }
        if (value8 == 0) goto bb11;
        value8 = read8(value1 + 1);
        token = 1;
        goto bb10;
bb17:;
        value8 = value10;
        token = 2;
        if (value10 != 42) goto bb10;
        value2 = value1 + 2;
        value10 = read8(value1 + 2);
        if (value10 == 0) goto bb38;
        for (;;) {
            value8 = read8(value2 + 1);
            value9 = value10 == 42;
            value10 = value8;
            if ((uint64_t)value9 ^ 1) goto bb20;
            if (value10 == 47) break;
bb20:;
            ++value2;
            if (value10 == 0) goto bb38;
        }
        value8 = read8(value2 + 2);
        value1 = value2 + 1;
        token = 1;
        goto bb10;
bb12:;
        ++value1;
        if (value10 == 0) goto bb38;
        for (;;) {
            if (value10 == value8) break;
            value10 = read8(value1 + 1);
            ++value1;
            if (value10 == 0) goto bb38;
        }
bb16:;
        value8 = read8(value1 + 1);
        token = 2;
        goto bb10;
bb8:;
        value11 = read8((uint64_t)value8 + 1223584);
        value9 = value8;
        value8 = value10;
        token = 2;
        if (((uint64_t)value11 & 70) == 0) goto bb10;
        value10 = read8((uint64_t)value10 + 1223584);
        if (((uint64_t)value10 & 70) == 0) goto bb86;
        value2 = 2;
        for (;;) {
            value8 = read8(value1 + value2);
            value3 = value2;
            value8 = read8((uint64_t)value8 + 1223584);
            ++value2;
            if (((uint64_t)value8 & 70) == 0) break;
        }
        value2 = value1 - 1 + value3;
        value5 = (uint64_t)value9 - 67;
        value8 = read8(value2 + 1);
        if (49 < ((uint64_t)value5 & 255)) goto bb50;
        value4 = (uint64_t)1 << (value5 & 63);
        if ((value4 & UINT64_C(0x400000004)) != 0) goto bb60;
        if ((value4 & UINT64_C(0x2000000020000)) != 0) goto bb51;
        if ((value4 & UINT64_C(0x100000001)) == 0) goto bb50;
        if ((value3 & UINT64_C(0xffffffff)) == 6) goto bb68;
bb50:;
        value1 = value2;
        token = 2;
        goto bb10;
bb68:;
        value3 = 1135231;
        value4 = value1 + 6;
        for (;;) {
            value10 = read8(value1);
            if (value10 == 0) break;
            value9 = read8(value3);
            value9 = read8((uint64_t)value9 + 1223840);
            value10 = read8((uint64_t)value10 + 1223840);
            if (value10 != value9) break;
            ++value1;
            ++value3;
            if (value1 == value4) goto bb73;
        }
        value9 = read8(value1);
        value10 = read8(value3);
        value10 = read8((uint64_t)value10 + 1223840);
        value9 = read8((uint64_t)value9 + 1223840);
        if (value9 != value10) goto bb50;
bb73:;
        value1 = value2;
        token = 4;
        goto bb10;
bb51:;
        if ((value3 & UINT64_C(0xffffffff)) == 7) goto bb80;
        if ((value3 & UINT64_C(0xffffffff)) == 4) goto bb87;
        value4 = 1135238;
        if ((value3 & UINT64_C(0xffffffff)) != 9) goto bb50;
        for (;;) {
            value10 = read8(value1);
            if (value10 == 0) break;
            value9 = read8(value4);
            value9 = read8((uint64_t)value9 + 1223840);
            value10 = read8((uint64_t)value10 + 1223840);
            if (value10 != value9) break;
            ++value4;
            ++value1;
            if (value4 == 1135247) goto bb59;
        }
        value9 = read8(value1);
        value10 = read8(value4);
        value10 = read8((uint64_t)value10 + 1223840);
        value9 = read8((uint64_t)value9 + 1223840);
        if (value9 != value10) goto bb50;
bb59:;
        value1 = value2;
        token = 5;
        goto bb10;
bb87:;
        value3 = 1127011;
        for (;;) {
            value10 = read8(value1);
            if (value10 == 0) break;
            value9 = read8(value3);
            value9 = read8((uint64_t)value9 + 1223840);
            value10 = read8((uint64_t)value10 + 1223840);
            if (value10 != value9) break;
            ++value3;
            ++value1;
            if (value3 == 1127015) goto bb59;
        }
        value9 = read8(value1);
        value10 = read8(value3);
        value10 = read8((uint64_t)value10 + 1223840);
        value9 = read8((uint64_t)value9 + 1223840);
        if (value9 != value10) goto bb50;
        goto bb59;
bb80:;
        value3 = 1134555;
        for (;;) {
            value10 = read8(value1);
            if (value10 == 0) break;
            value9 = read8(value3);
            value9 = read8((uint64_t)value9 + 1223840);
            value10 = read8((uint64_t)value10 + 1223840);
            if (value10 != value9) break;
            ++value3;
            ++value1;
            if (value3 == 1134562) goto bb85;
        }
        value9 = read8(value1);
        value10 = read8(value3);
        value10 = read8((uint64_t)value10 + 1223840);
        value9 = read8((uint64_t)value9 + 1223840);
        if (value9 != value10) goto bb50;
bb85:;
        value1 = value2;
        token = 6;
        goto bb10;
bb60:;
        if ((value3 & UINT64_C(0xffffffff)) == 3) goto bb74;
        value4 = 1129849;
        if ((value3 & UINT64_C(0xffffffff)) != 7) goto bb50;
        for (;;) {
            value10 = read8(value1);
            if (value10 == 0) break;
            value9 = read8(value4);
            value9 = read8((uint64_t)value9 + 1223840);
            value10 = read8((uint64_t)value10 + 1223840);
            if (value10 != value9) break;
            ++value4;
            ++value1;
            if (value4 == 1129856) goto bb67;
        }
        value9 = read8(value1);
        value10 = read8(value4);
        value10 = read8((uint64_t)value10 + 1223840);
        value9 = read8((uint64_t)value9 + 1223840);
        if (value9 != value10) goto bb50;
bb67:;
        value1 = value2;
        token = 3;
        goto bb10;
bb74:;
        value3 = 1129222;
        value6 = 2;
        for (;;) {
            value10 = read8(value1);
            if (value10 == 0) break;
            value9 = read8(value3);
            value9 = read8((uint64_t)value9 + 1223840);
            value10 = read8((uint64_t)value10 + 1223840);
            if (value10 != value9) break;
            value5 = value6;
            ++value1;
            ++value3;
            value6 = (uint64_t)value5 - 1;
            if (value5 < 1) goto bb79;
        }
        value9 = read8(value1);
        value10 = read8(value3);
        value10 = read8((uint64_t)value10 + 1223840);
        value9 = read8((uint64_t)value9 + 1223840);
        if (value9 != value10) goto bb50;
bb79:;
        value1 = value2;
        token = 7;
        goto bb10;
bb86:;
        token = 2;
        goto bb10;
bb39:;
        if (23 < (((uint64_t)value8 + 247) & 255)) goto bb8;
        if (((UINT64_C(0x100003600) >> (value8 & 63)) & 1) ^ 1) goto bb8;
        value8 = value10;
        token = 1;
        goto bb10;
bb32:;
        if (value8 != 91) goto bb6;
        ++value1;
        if (value10 == 0) goto bb38;
        for (;;) {
            if (value10 == 93) break;
            value10 = read8(value1 + 1);
            ++value1;
            if (value10 == 0) goto bb38;
        }
        if (value10 != 0) goto bb16;
        goto bb38;
bb6:;
        if (value8 == 96) goto bb12;
        goto bb8;
    }
    return (struct nirvana_result){.pc = value2};
bb11:;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    (void)(read64(value0 + 8));
    return (struct nirvana_result){.pc = UINT64_C(0x5d627), .returned = 1, .rax = state == 1};
bb38:;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    value0 += 8;
    (void)(read64(value0));
    (void)(read64(value0 + 8));
    return (struct nirvana_result){.pc = UINT64_C(0x5d755), .returned = 1, .rax = 0};
bb93:;
    return (struct nirvana_result){.pc = UINT64_C(0x5da82), .returned = 1, .rax = 0};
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
