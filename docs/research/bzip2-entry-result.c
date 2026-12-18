/* Entry-only region. Result = exit PC and, only when returned is set, RAX before RET.
   Observes RAM; no register writeback or PC resumption.
   1661 straight-line instructions in 331 ordered runs. No intermediate PC observations.
   Stop before CALL at 0x19e52 (106066).
   Stop before CALL at 0x1a149 (106825).
   Stop before module effect at 0x1a200 (107008).
   Stop before module effect at 0x1a6b7 (108215).
   Stop before CALL at 0x1ac52 (109650).
   Stop before RET at 0x1b33b (111419).
   Stop before CALL at 0x1b779 (112505).
   Stop before CALL at 0x1bb37 (113463).
   Stop before CALL at 0x1c19b (115099).
   Stop before CALL at 0x1c341 (115521).
   Stop before CALL at 0x1c495 (115861).
   Stop before module effect at 0x1c514 (115988).
   Initial table 152600, slots [3] -> 0x19eb0 (106160).
   Initial table 152600, slots [24] -> 0x19f28 (106280).
   Initial table 152600, slots [23] -> 0x19fa0 (106400).
   Initial table 152600, slots [25] -> 0x1a2c0 (107200).
   Initial table 152600, slots [26] -> 0x1a378 (107384).
   Initial table 152600, slots [30] -> 0x1a418 (107544).
   Initial table 152600, slots [28] -> 0x1a4b8 (107704).
   Initial table 152600, slots [22] -> 0x1a510 (107792).
   Initial table 152600, slots [16] -> 0x1a580 (107904).
   Initial table 152600, slots [18] -> 0x1a6e0 (108256).
   Initial table 152600, slots [19] -> 0x1a7d0 (108496).
   Initial table 152600, slots [29] -> 0x1a900 (108800).
   Initial table 152600, slots [27] -> 0x1aa10 (109072).
   Initial table 152600, slots [12] -> 0x1aa88 (109192).
   Initial table 152600, slots [9] -> 0x1ab00 (109312).
   Initial table 152600, slots [8] -> 0x1ab80 (109440).
   Initial table 152600, slots [11] -> 0x1acb0 (109744).
   Initial table 152600, slots [10] -> 0x1ad30 (109872).
   Initial table 152600, slots [7] -> 0x1adb0 (110000).
   Initial table 152600, slots [6] -> 0x1ae30 (110128).
   Initial table 152600, slots [5] -> 0x1aea0 (110240).
   Initial table 152600, slots [4] -> 0x1af10 (110352).
   Initial table 152600, slots [15] -> 0x1af80 (110464).
   Initial table 152600, slots [33] -> 0x1aff8 (110584).
   Initial table 152600, slots [32] -> 0x1b068 (110696).
   Initial table 152600, slots [1] -> 0x1b0e0 (110816).
   Initial table 152600, slots [0] -> 0x1b150 (110928).
   Initial table 152600, slots [17] -> 0x1b1c0 (111040).
   Initial table 152600, slots [21] -> 0x1b1d0 (111056).
   Initial table 152600, slots [20] -> 0x1b340 (111424).
   Initial table 152600, slots [35] -> 0x1b3c0 (111552).
   Initial table 152600, slots [34] -> 0x1b440 (111680).
   Initial table 152600, slots [14] -> 0x1b4b0 (111792).
   Initial table 152600, slots [13] -> 0x1b528 (111912).
   Initial table 152600, slots [39] -> 0x1b5a0 (112032).
   Initial table 152600, slots [38] -> 0x1b628 (112168).
   Initial table 152600, slots [2] -> 0x1b6a0 (112288).
   Initial table 152600, slots [31] -> 0x1b810 (112656).
   Initial table 152600, slots [37] -> 0x1b880 (112768).
   Initial table 152600, slots [36] -> 0x1b900 (112896).
   Other exits retain the actual transfer target. */
#include <stdint.h>
/* Input roles inferred from the byte refill and cursor updates. */
/* arg0: input machine register 3 */
/* stack_pointer: input machine register 4 */
/* arg2: input machine register 5 */
/* bit_state: input machine register 7 */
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

static inline uint64_t nirvana_check_memory(struct nirvana_memory *m, uint64_t address, uint64_t width, unsigned alignment, unsigned access) {
    (void)access;
    (void)nirvana_offset(m, address, width);
    if (address & (alignment - UINT64_C(1))) abort();
    return address;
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

static inline int32_t nirvana_signed32(uint64_t value) { return (int32_t)((int64_t)(value & UINT64_C(2147483647)) - (int64_t)(value & UINT64_C(2147483648))); }
static inline int refill_byte(struct nirvana_memory m, uint64_t state_base,
                               uint64_t input_stream, uint32_t *bit_count) {
    uint32_t input_remaining = read32(input_stream + 8);
    if (input_remaining == 0) return 0;
    uint32_t buffered_bits = *bit_count;
    uint64_t input_cursor = read64(input_stream);
    uint32_t bit_buffer = read32(state_base + 32);
    buffered_bits += 8u;
    uint8_t input_byte = read8(input_cursor);
    write32(state_base + 36, buffered_bits);
    write32(state_base + 32, ((uint64_t)bit_buffer << 8) | input_byte);
    uint64_t consumed_low_addr = input_stream + 12;
    uint32_t consumed_low = read32(consumed_low_addr) + 1;
    write32(consumed_low_addr, consumed_low);
    write64(input_stream, input_cursor + 1);
    write32(input_stream + 8, input_remaining - 1);
    if (consumed_low == 0) {
        uint64_t consumed_high_addr = input_stream + 16;
        uint32_t consumed_high = read32(consumed_high_addr);
        write32(consumed_high_addr, (uint64_t)consumed_high + 1);
    }
    *bit_count = buffered_bits;
    return 1;
}

static inline int ensure_bits(struct nirvana_memory m, uint64_t state_base,
                              uint32_t *bit_count, uint32_t required) {
    while (nirvana_signed32(*bit_count) < nirvana_signed32(required)) {
        uint64_t input_stream = read64(state_base);
        if (!refill_byte(m, state_base, input_stream, bit_count)) return 0;
    }
    return 1;
}

struct nirvana_result nirvana_readable(uint64_t arg0, uint64_t stack_pointer, uint64_t arg2, uint64_t bit_state, uint64_t arg4, uint64_t arg5, uint64_t arg6, uint64_t arg7, uint8_t *memory, uint64_t base, uint64_t size) {
    struct nirvana_memory m = {memory, base, size};
    uint32_t buffered_bits;
    uint64_t value3;
    uint32_t value4;
    uint32_t value5;
    uint64_t input_stream;
    uint32_t value7;
    uint32_t value8;
    uint32_t value9;
    uint32_t code_bits;
    uint32_t value11;
    uint32_t value12;
    uint64_t value13;
    uint64_t value14;
    uint32_t value15;
    uint64_t value16;
    uint64_t value17;
    uint64_t target_pc;
    uint64_t value19;
    uint32_t value30;
    uint32_t value32;
    uint32_t value33;
    uint32_t bit_width;
    uint32_t bit_buffer;
    uint64_t value41;
    uint64_t value42;
    uint32_t bit_offset;
    uint8_t value45;
    uint8_t value56;
    uint32_t value75;
    uint32_t value94;
    uint64_t state_base;
    uint64_t value121;
    uint32_t return_code;
    uint32_t value127;
    uint32_t value129;
    uint32_t value131;
    uint64_t frame_base;
    uint32_t value136;
    uint32_t value137;
    write64(stack_pointer - 8, arg7);
    write64(stack_pointer - 16, arg6);
    write64(stack_pointer - 24, arg5);
    write64(stack_pointer - 32, arg4);
    write64(stack_pointer - 40, arg2);
    write64(stack_pointer - 48, arg0);
    input_stream = read64(bit_state);
    value19 = read64(171544);
    write64(stack_pointer - 296 + 232, value19);
    uint32_t state = read32(bit_state + 8);
    state_base = bit_state;
    frame_base = stack_pointer - 296;
    value16 = bit_state;
    value17 = bit_state;
    if (state == 10) goto bb3;
    uint32_t value20 = read32(state_base + 64064);
    value13 = nirvana_check_memory(&m, (bit_state + 64036), 4, 1, 1);
    uint32_t value21 = read32(value13);
    uint32_t state_index = state - 11;
    uint32_t value23 = read32(bit_state + 64040);
    value13 = nirvana_check_memory(&m, (state_base + 64044), 4, 1, 1);
    value11 = read32(value13);
    write32(frame_base + 16, value20);
    uint32_t value24 = read32(state_base + 64084);
    write32(frame_base + 24, value23);
    uint32_t value25 = read32(state_base + 64060);
    write32(frame_base + 28, value24);
    uint32_t value26 = read32(state_base + 64112);
    write32(frame_base + 64, value25);
    uint32_t value27 = read32(state_base + 64076);
    write32(frame_base + 44, value26);
    value13 = read64(state_base + 64136);
    write32(frame_base + 32, value27);
    uint32_t value28 = read32(state_base + 64088);
    write64(frame_base + 8, value13);
    value13 = nirvana_check_memory(&m, (state_base + 64048), 4, 1, 1);
    value15 = read32(value13);
    write32(frame_base + 40, value28);
    uint32_t value29 = read32(state_base + 64116);
    value30 = read32(state_base + 64052);
    uint32_t value31 = read32(state_base + 64056);
    write32(frame_base + 36, value29);
    value7 = read32(state_base + 64068);
    value32 = read32(state_base + 64072);
    value5 = read32(state_base + 64080);
    value33 = read32(state_base + 64092);
    value13 = nirvana_check_memory(&m, (state_base + 64096), 4, 1, 1);
    value9 = read32(value13);
    bit_width = read32(state_base + 64100);
    value13 = nirvana_check_memory(&m, (state_base + 64104), 4, 1, 1);
    code_bits = read32(value13);
    value13 = nirvana_check_memory(&m, (state_base + 64108), 4, 1, 1);
    value12 = read32(value13);
    value14 = nirvana_check_memory(&m, (state_base + 64120), 16, 1, 1);
    value13 = read64(value14);
    value14 = read64(value14 + 8);
    value136 = value31;
    value8 = value21;
    if (39 < state_index) goto bb325;
    target_pc = nirvana_sext32(read32((uint64_t)state_index * 4 + 152600)) + 152600;
    switch ((uint64_t)target_pc) {
    case 0x19fa0ULL: goto state_34; /* initial state 34, slot 23 */
    case 0x1a418ULL: goto state_41; /* initial state 41, slot 30 */
    case 0x1a4b8ULL: goto state_39; /* initial state 39, slot 28 */
    case 0x1a6e0ULL: goto bb93; /* initial state 29, slot 18 */
    case 0x1a7d0ULL: goto state_30; /* initial state 30, slot 19 */
    case 0x1a900ULL: goto state_40; /* initial state 40, slot 29 */
    case 0x1b900ULL: { /* initial state 47, slot 36 */
        buffered_bits = read32(state_base + 36);
state_47:;
        write32(state_base + 8, 47);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value89 = read32(state_base + 3180);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        write32(state_base + 3180, ((uint64_t)value89 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_48:;
        write32(state_base + 8, 48);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value88 = read32(state_base + 3180);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        write32(state_base + 3180, ((uint64_t)value88 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_49:;
        write32(state_base + 8, 49);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value87 = read32(state_base + 3180);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        write32(state_base + 3180, ((uint64_t)value87 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_50:;
        write32(state_base + 8, 50);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value86 = read32(state_base + 3180);
        buffered_bits -= 8;
        write32(state_base + 8, 1);
        write32(state_base + 36, buffered_bits);
        write32(state_base + 3180, ((uint64_t)value86 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
        return_code = 4;
        goto write_state;
    }
    case 0x1b880ULL: { /* initial state 48, slot 37 */
        buffered_bits = read32(state_base + 36);
        goto state_48;
    }
    case 0x1b810ULL: { /* initial state 42, slot 31 */
        buffered_bits = read32(state_base + 36);
state_42:;
        write32(state_base + 8, 42);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) == 'r') goto state_43;
        break;
    }
    case 0x1b6a0ULL: { /* initial state 13, slot 2 */
        buffered_bits = read32(state_base + 36);
state_13:;
        write32(state_base + 8, 13);
        while (nirvana_signed32(buffered_bits) <= 7) {
            if (!refill_byte(m, state_base, input_stream, &buffered_bits)) goto set_result_0;
        }
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        value45 = bit_buffer >> (buffered_bits & 31);
        if (value45 < '1' || value45 > '9') goto bb367;
        write64(frame_base + 48, input_stream);
        (void)(read64(input_stream + 56));
        write32(state_base + 40, (uint64_t)value45 - 48);
        value45 = read8(state_base + 44);
        (void)(read64(input_stream + 72));
        value3 = nirvana_check_memory(&m, (frame_base + 144), 16, 16, 2);
        write64(value3, value13);
        write64(value3 + 8, value14);
        value3 = nirvana_check_memory(&m, (frame_base + 208), 4, 1, 2);
        write32(value3, value15);
        if (value45 == 0) goto bb9;
        write32(frame_base + 128, value5);
        write32(frame_base + 72, value7);
        value3 = nirvana_check_memory(&m, (frame_base + 112), 4, 1, 2);
        write32(value3, value9);
        value3 = nirvana_check_memory(&m, (frame_base + 96), 4, 1, 2);
        write32(value3, code_bits);
        value3 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 2);
        write32(value3, value12);
        value3 = nirvana_check_memory(&m, (frame_base + 68), 4, 1, 2);
        write32(value3, value11);
        value3 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 2);
        write32(value3, value8);
        value19 = nirvana_check_memory(&m, (frame_base + 160), 16, 16, 2);
        write64(value19, value16);
        write64(value19 + 8, value17);
        return (struct nirvana_result){.pc = UINT64_C(0x1b779)};
    }
    case 0x1b628ULL: { /* initial state 49, slot 38 */
        buffered_bits = read32(state_base + 36);
        goto state_49;
    }
    case 0x1b5a0ULL: { /* initial state 50, slot 39 */
        buffered_bits = read32(state_base + 36);
        goto state_50;
    }
    case 0x1b528ULL: { /* initial state 24, slot 13 */
        buffered_bits = read32(state_base + 36);
state_24:;
        write32(state_base + 8, 24);
        if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        --buffered_bits;
        write32(state_base + 56, 0);
        write32(state_base + 36, buffered_bits);
        write8(state_base + 20, (bit_buffer >> (buffered_bits & 31)) & 1);
state_25:;
        write32(state_base + 8, 25);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value85 = read32(state_base + 56);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        write32(state_base + 56, ((uint64_t)value85 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_26:;
        write32(state_base + 8, 26);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value74 = read32(state_base + 56);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        write32(state_base + 56, ((uint64_t)value74 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_27:;
        write32(state_base + 8, 27);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        uint32_t value50 = ((read32(state_base + 56) << 8) & UINT64_C(0xffffffff)) | (uint8_t)(bit_buffer >> (buffered_bits & 31));
        write32(state_base + 36, buffered_bits);
        write32(state_base + 56, value50);
        if (nirvana_signed32(value50) < 0) break;
        value16 = nirvana_sext32(read32(state_base + 40));
        if (nirvana_signed32(value50) > nirvana_signed32((uint64_t)value16 * 100000 + 10)) break;
        value8 = 0;
bb84:;
        value16 = nirvana_sext32(value8);
state_28:;
        write32(state_base + 8, 28);
        if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto bb321;
        bit_buffer = read32(state_base + 32);
        --buffered_bits;
        write32(state_base + 36, buffered_bits);
        write8(state_base + 3452 + value16, (bit_buffer >> (buffered_bits & 31)) & 1);
        ++value16;
        if (nirvana_signed32(value16) <= 15) goto state_28;
        write64(state_base + 3196, 0);
        write64(state_base + 3444, 0);
        return (struct nirvana_result){.pc = UINT64_C(0x1a6b7)};
    }
    case 0x1b4b0ULL: { /* initial state 25, slot 14 */
        buffered_bits = read32(state_base + 36);
        goto state_25;
    }
    case 0x1b440ULL: { /* initial state 45, slot 34 */
        buffered_bits = read32(state_base + 36);
        goto state_45;
    }
    case 0x1b3c0ULL: { /* initial state 46, slot 35 */
        buffered_bits = read32(state_base + 36);
        goto state_46;
    }
    case 0x1b340ULL: { /* initial state 31, slot 20 */
        buffered_bits = read32(state_base + 36);
state_31:;
        write32(state_base + 8, 31);
        if (!ensure_bits(m, state_base, &buffered_bits, 15)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 15;
        write32(state_base + 36, buffered_bits);
        uint16_t value84 = (bit_buffer >> (buffered_bits & 31)) & 32767;
        value136 = value84;
        if (value84 == 0) {
            return_code = (uint32_t)-4;
            value136 = 0;
            goto write_state;
        }
        write32(frame_base + 24, 0);
        value8 = 0;
bb237:;
        value41 = nirvana_sext32(value8);
bb238:;
        write64(frame_base + 48, value41);
        value75 = read32(frame_base + 24);
        value8 = value41;
state_32:;
        write32(state_base + 8, 32);
        if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto bb323;
        bit_buffer = read32(state_base + 32);
        --buffered_bits;
        write32(state_base + 36, buffered_bits);
        if (((bit_buffer >> (buffered_bits & 31)) & 1) ^ 1) goto bb400;
        ++value75;
        if (nirvana_signed32(value30) > nirvana_signed32(value75)) goto state_32;
        write32(frame_base + 24, value75);
        return_code = (uint32_t)-4;
        goto write_state;
    }
    case 0x1a510ULL: { /* initial state 33, slot 22 */
state_33:;
        write32(state_base + 8, 33);
        buffered_bits = read32(state_base + 36);
        if (!ensure_bits(m, state_base, &buffered_bits, 5)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        uint32_t value49 = buffered_bits + UINT64_C(0xfffffffb);
        write32(state_base + 36, value49);
        value33 = (bit_buffer >> (value49 & 31)) & 31;
        value8 = 0;
bb30:;
        if (nirvana_signed32(value8) < nirvana_signed32(value15)) goto bb23;
        ++value11;
        goto bb32;
    }
    case 0x1b1d0ULL: { /* initial state 32, slot 21 */
        buffered_bits = read32(state_base + 36);
        goto bb237;
    }
    case 0x1b1c0ULL: { /* initial state 28, slot 17 */
        buffered_bits = read32(state_base + 36);
        goto bb84;
    }
    case 0x1b150ULL: { /* initial state 11, slot 0 */
        buffered_bits = read32(state_base + 36);
state_11:;
        write32(state_base + 8, 11);
        while (nirvana_signed32(buffered_bits) <= 7) {
            if (!refill_byte(m, state_base, input_stream, &buffered_bits)) goto set_result_0;
        }
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'Z') goto set_result_neg5;
state_12:;
        write32(state_base + 8, 12);
        while (nirvana_signed32(buffered_bits) <= 7) {
            if (!refill_byte(m, state_base, input_stream, &buffered_bits)) goto set_result_0;
        }
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) == 'h') goto state_13;
        goto set_result_neg5;
    }
    case 0x1b0e0ULL: { /* initial state 12, slot 1 */
        buffered_bits = read32(state_base + 36);
        goto state_12;
    }
    case 0x1b068ULL: { /* initial state 43, slot 32 */
        buffered_bits = read32(state_base + 36);
        goto state_43;
    }
    case 0x1aff8ULL: { /* initial state 44, slot 33 */
        buffered_bits = read32(state_base + 36);
        goto state_44;
    }
    case 0x1af80ULL: { /* initial state 26, slot 15 */
        buffered_bits = read32(state_base + 36);
        goto state_26;
    }
    case 0x1af10ULL: { /* initial state 15, slot 4 */
        buffered_bits = read32(state_base + 36);
state_15:;
        write32(state_base + 8, 15);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'A') break;
state_16:;
        write32(state_base + 8, 16);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'Y') break;
state_17:;
        write32(state_base + 8, 17);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 0x26) break;
state_18:;
        write32(state_base + 8, 18);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'S') break;
state_19:;
        write32(state_base + 8, 19);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'Y') break;
        uint32_t value70 = read32(state_base + 48);
        uint32_t value71 = read32(state_base + 52);
        write32(state_base + 48, (uint64_t)value70 + 1);
        if (nirvana_signed32(value71) <= 1) goto bb159;
        (void)(read64(167040));
        write32(frame_base + 112, value5);
        write32(frame_base + 68, value7);
        value3 = nirvana_check_memory(&m, (frame_base + 208), 4, 1, 2);
        write32(value3, value15);
        value3 = nirvana_check_memory(&m, (frame_base + 144), 16, 16, 2);
        write64(value3, value13);
        write64(value3 + 8, value14);
        value3 = nirvana_check_memory(&m, (frame_base + 128), 16, 16, 2);
        write64(value3, value16);
        write64(value3 + 8, value17);
        value3 = nirvana_check_memory(&m, (frame_base + 96), 4, 1, 2);
        write32(value3, value9);
        value3 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 2);
        write32(value3, code_bits);
        value3 = nirvana_check_memory(&m, (frame_base + 72), 4, 1, 2);
        write32(value3, value12);
        value3 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 2);
        write32(value3, value11);
        value19 = nirvana_check_memory(&m, (frame_base + 48), 4, 1, 2);
        write32(value19, value8);
        return (struct nirvana_result){.pc = UINT64_C(0x1ac52)};
    }
    case 0x1aea0ULL: { /* initial state 16, slot 5 */
        buffered_bits = read32(state_base + 36);
        goto state_16;
    }
    case 0x1ae30ULL: { /* initial state 17, slot 6 */
        buffered_bits = read32(state_base + 36);
        goto state_17;
    }
    case 0x1adb0ULL: { /* initial state 18, slot 7 */
        buffered_bits = read32(state_base + 36);
        goto state_18;
    }
    case 0x1ad30ULL: { /* initial state 21, slot 10 */
        buffered_bits = read32(state_base + 36);
        goto state_21;
    }
    case 0x1acb0ULL: { /* initial state 22, slot 11 */
        buffered_bits = read32(state_base + 36);
        goto state_22;
    }
    case 0x1ab80ULL: { /* initial state 19, slot 8 */
        buffered_bits = read32(state_base + 36);
        goto state_19;
    }
    case 0x1ab00ULL: { /* initial state 20, slot 9 */
        buffered_bits = read32(state_base + 36);
        goto state_20;
    }
    case 0x1aa88ULL: { /* initial state 23, slot 12 */
        buffered_bits = read32(state_base + 36);
        goto state_23;
    }
    case 0x1aa10ULL: { /* initial state 38, slot 27 */
state_38:;
        write32(state_base + 8, 38);
        buffered_bits = read32(state_base + 36);
        if (!ensure_bits(m, state_base, &buffered_bits, bit_width)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        bit_offset = buffered_bits - bit_width;
        code_bits = (bit_buffer >> (bit_offset & 31)) & ((UINT32_C(1) << (bit_width & 31)) - 1);
bb63:;
        write32(state_base + 36, bit_offset);
        if (nirvana_signed32(bit_width) > 20) break;
        value41 = nirvana_sext32(bit_width);
        uint32_t value48 = read32(value13 + value41 * 4);
        if (nirvana_signed32(value48) >= nirvana_signed32(code_bits)) goto bb382;
        ++bit_width;
state_39:;
        write32(state_base + 8, 39);
        buffered_bits = read32(state_base + 36);
        if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        bit_offset = buffered_bits - 1;
        value45 = (bit_buffer >> (bit_offset & 31)) & 1;
        code_bits = ((uint64_t)code_bits << 1) | value45;
        value12 = value45;
        goto bb63;
    }
    case 0x1a580ULL: { /* initial state 27, slot 16 */
        buffered_bits = read32(state_base + 36);
        goto state_27;
    }
    case 0x1a378ULL: { /* initial state 37, slot 26 */
state_37:;
        write32(state_base + 8, 37);
        buffered_bits = read32(state_base + 36);
        if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        bit_offset = buffered_bits - 1;
        value45 = (bit_buffer >> (bit_offset & 31)) & 1;
        code_bits = ((uint64_t)code_bits << 1) | value45;
        value12 = value45;
bb45:;
        write32(state_base + 36, bit_offset);
        if (nirvana_signed32(bit_width) > 20) break;
        value41 = nirvana_sext32(bit_width);
        uint32_t value46 = read32(value13 + value41 * 4);
        if (nirvana_signed32(value46) >= nirvana_signed32(code_bits)) goto bb369;
        ++bit_width;
        goto state_37;
    }
    case 0x1a2c0ULL: { /* initial state 36, slot 25 */
        write32(state_base + 8, 36);
        buffered_bits = read32(state_base + 36);
        if (!ensure_bits(m, state_base, &buffered_bits, bit_width)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        bit_offset = buffered_bits - bit_width;
        code_bits = (bit_buffer >> (bit_offset & 31)) & ((UINT32_C(1) << (bit_width & 31)) - 1);
        goto bb45;
    }
    case 0x19f28ULL: { /* initial state 35, slot 24 */
        buffered_bits = read32(state_base + 36);
        goto state_35;
    }
    case 0x19eb0ULL: { /* initial state 14, slot 3 */
        write32(state_base + 8, 14);
        buffered_bits = read32(state_base + 36);
        if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
        bit_buffer = read32(state_base + 32);
        buffered_bits -= 8;
        write32(state_base + 36, buffered_bits);
        uint32_t value40 = bit_buffer >> (buffered_bits & 31);
        if ((uint8_t)value40 == 0x17) goto state_42;
        if ((uint8_t)value40 != '1') break;
        goto state_15;
    }
    default: {
        return (struct nirvana_result){.pc = target_pc};
    }
    }
set_result_neg4:;
    return_code = (uint32_t)-4;
write_state:;
    uint32_t value76 = read32(frame_base + 64);
    uint32_t value77 = read32(frame_base + 32);
    value16 = nirvana_check_memory(&m, (frame_base + 24), 4, 1, 1);
    uint32_t value78 = read32(value16);
    write32(state_base + 64052, value30);
    write32(state_base + 64060, value76);
    uint32_t value79 = read32(frame_base + 16);
    write32(state_base + 64076, value77);
    uint32_t value80 = read32(frame_base + 40);
    write32(state_base + 64064, value79);
    uint32_t value81 = read32(frame_base + 28);
    write32(state_base + 64088, value80);
    uint32_t value82 = read32(frame_base + 36);
    write32(state_base + 64084, value81);
    uint32_t value83 = read32(frame_base + 44);
    write32(state_base + 64056, value136);
    write32(state_base + 64112, value83);
    value16 = read64(frame_base + 8);
    write32(state_base + 64068, value7);
    write32(state_base + 64072, value32);
    write32(state_base + 64080, value5);
    write32(state_base + 64092, value33);
    write32(state_base + 64116, value82);
    write64(state_base + 64136, value16);
    value16 = nirvana_check_memory(&m, (state_base + 64036), 16, 1, 2);
    write64(value16, value8 | ((uint64_t)value78 << 32));
    write64(value16 + 8, value11 | ((uint64_t)value15 << 32));
    value16 = nirvana_check_memory(&m, (state_base + 64096), 16, 1, 2);
    write64(value16, value9 | ((uint64_t)bit_width << 32));
    write64(value16 + 8, code_bits | ((uint64_t)value12 << 32));
    value3 = nirvana_check_memory(&m, (state_base + 64120), 16, 1, 2);
    write64(value3, value13);
    write64(value3 + 8, value14);
    value3 = read64(frame_base + 232);
    value13 = read64(171544);
    if (value3 == value13) {
        value19 = frame_base + 248;
        (void)(read64(value19));
        value19 += 8;
        (void)(read64(value19));
        value19 += 8;
        (void)(read64(value19));
        value19 += 8;
        (void)(read64(value19));
        value19 += 8;
        (void)(read64(value19));
        (void)(read64(value19 + 8));
        return (struct nirvana_result){.pc = UINT64_C(0x1b33b), .returned = 1, .rax = return_code};
    }
    return (struct nirvana_result){.pc = UINT64_C(0x1c495)};
set_result_0:;
    return_code = 0;
    goto write_state;
state_43:;
    write32(state_base + 8, 43);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    return_code = (uint32_t)-4;
    if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'E') goto write_state;
state_44:;
    write32(state_base + 8, 44);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != '8') goto set_result_neg4;
state_45:;
    write32(state_base + 8, 45);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'P') goto set_result_neg4;
state_46:;
    write32(state_base + 8, 46);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 0x90) goto set_result_neg4;
    write32(state_base + 3180, 0);
    goto state_47;
bb9:;
    write32(frame_base + 112, value5);
    write32(frame_base + 68, value7);
    value3 = nirvana_check_memory(&m, (frame_base + 128), 16, 16, 2);
    write64(value3, value16);
    write64(value3 + 8, value17);
    value3 = nirvana_check_memory(&m, (frame_base + 96), 4, 1, 2);
    write32(value3, value9);
    value3 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 2);
    write32(value3, code_bits);
    value3 = nirvana_check_memory(&m, (frame_base + 72), 4, 1, 2);
    write32(value3, value12);
    value3 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 2);
    write32(value3, value11);
    value19 = nirvana_check_memory(&m, (frame_base + 48), 4, 1, 2);
    write32(value19, value8);
    return (struct nirvana_result){.pc = UINT64_C(0x19e52)};
bb367:;
    write32(state_base + 40, value45);
set_result_neg5:;
    return_code = (uint32_t)-5;
    goto write_state;
bb321:;
    return_code = 0;
    value8 = value16;
    goto write_state;
bb400:;
    value41 = read64(frame_base + 48);
    write32(frame_base + 24, value75);
    if (nirvana_signed32(value41) <= 18001) {
        value45 = read8(frame_base + 24);
        write8(state_base + 25886 + value41, value45);
    }
    ++value41;
    if (nirvana_signed32(value136) > nirvana_signed32(value41)) {
        write32(frame_base + 24, 0);
        goto bb238;
    }
    value127 = (value136 == 18002) | (((((uint64_t)value136 - 18002) & UINT64_C(0xffffffff)) >> 31) ^ ((((uint64_t)value136 ^ 18002) & (value136 ^ (((uint64_t)value136 - 18002) & UINT64_C(0xffffffff))) & UINT64_C(0x80000000)) != 0)) ? value136 : 18002;
    uint32_t value106 = 0;
    value45 = 0;
    if (nirvana_signed32(value30) <= 0) goto bb407;
    for (;;) {
        write8(frame_base + 226 + value45, value106);
        ++value106;
        value45 = value106;
        if (nirvana_signed32(value45) >= nirvana_signed32(value30)) break;
    }
bb407:;
    value45 = 0;
    value8 = 0;
    if (nirvana_signed32(value136) <= 0) goto bb413;
    write32(frame_base + 48, value7);
    write32(frame_base + 96, value33);
    write32(frame_base + 112, value5);
    write32(frame_base + 72, bit_width);
    write32(frame_base + 160, value30);
    value41 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 2);
    write32(value41, value12);
    value41 = nirvana_check_memory(&m, (frame_base + 68), 4, 1, 2);
    write32(value41, code_bits);
    value41 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 2);
    write32(value41, value9);
    value41 = nirvana_check_memory(&m, (frame_base + 128), 16, 16, 2);
    write64(value41, value16);
    write64(value41 + 8, value17);
    value16 = nirvana_check_memory(&m, (frame_base + 144), 16, 16, 2);
    write64(value16, value13);
    write64(value16 + 8, value14);
    value13 = nirvana_check_memory(&m, (frame_base + 208), 4, 1, 2);
    write32(value13, value15);
    value13 = value45;
    value137 = value127;
    for (;;) {
        value45 = read8(state_base + 25886 + value13);
        value56 = read8(frame_base + 226 + value45);
        if (value45 != 0) break;
        write8(state_base + 7884 + value13, value56);
        ++value13;
        write8(frame_base + 226, value56);
        if (nirvana_signed32(value137) <= nirvana_signed32(value13)) goto bb412;
    }
    return (struct nirvana_result){.pc = UINT64_C(0x1c19b)};
bb412:;
    value7 = read32(frame_base + 48);
    value33 = read32(frame_base + 96);
    value13 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 1);
    value12 = read32(value13);
    value13 = nirvana_check_memory(&m, (frame_base + 68), 4, 1, 1);
    code_bits = read32(value13);
    value13 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 1);
    value9 = read32(value13);
    value5 = read32(frame_base + 112);
    value13 = nirvana_check_memory(&m, (frame_base + 128), 16, 16, 1);
    value16 = read64(value13);
    value17 = read64(value13 + 8);
    value30 = read32(frame_base + 160);
    value14 = nirvana_check_memory(&m, (frame_base + 144), 16, 16, 1);
    value13 = read64(value14);
    value14 = read64(value14 + 8);
    bit_width = read32(frame_base + 72);
    value41 = nirvana_check_memory(&m, (frame_base + 208), 4, 1, 1);
    value15 = read32(value41);
    value127 = value137;
    value8 = value137;
bb413:;
    value136 = value127;
    value11 = 0;
bb32:;
    if (nirvana_signed32(value11) < nirvana_signed32(value30)) goto state_33;
    if (nirvana_signed32(value30) <= 0) {
        uint32_t value43 = read32(state_base + 3192);
        write32(frame_base + 64, (uint64_t)value43 + 1);
        value13 = nirvana_sext32(read32(state_base + 40));
        write32(frame_base + 32, value13 * 100000);
        write64(state_base + 68, 0);
        write64(state_base + 1084, 0);
        return (struct nirvana_result){.pc = UINT64_C(0x1a200)};
    }
    write32(frame_base + 48, bit_width);
    write32(frame_base + 68, value33);
    write64(frame_base + 16, state_base + nirvana_sext32(value30) * 4);
    write32(frame_base + 72, value32);
    value41 = nirvana_sext32(value15) + state_base;
    write32(frame_base + 112, value136);
    write32(frame_base + 128, value30);
    write64(frame_base + 144, state_base);
    value42 = nirvana_check_memory(&m, (frame_base + 32), 4, 1, 2);
    write32(value42, value12);
    value42 = nirvana_check_memory(&m, (frame_base + 64), 4, 1, 2);
    write32(value42, code_bits);
    value42 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 2);
    write32(value42, value9);
    value42 = nirvana_check_memory(&m, (frame_base + 80), 16, 16, 2);
    write64(value42, value16);
    write64(value42 + 8, value17);
    value16 = nirvana_check_memory(&m, (frame_base + 96), 16, 16, 2);
    write64(value16, value13);
    write64(value16 + 8, value14);
    value3 = state_base + 43888 - 43888;
    if (nirvana_signed32(value15) <= 0) goto bb37;
    for (;;) {
        (void)(read8(value3 + 43888));
        ++value3;
        if (value41 == value3) break;
    }
bb37:;
    write64(frame_base - 16, value15);
    return (struct nirvana_result){.pc = UINT64_C(0x1a149)};
bb23:;
    if (19 < ((value33 + UINT64_C(0xffffffff)) & UINT64_C(0xffffffff))) goto set_result_neg4;
state_34:;
    write32(state_base + 8, 34);
    buffered_bits = read32(state_base + 36);
    if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    --buffered_bits;
    write32(state_base + 36, buffered_bits);
    if ((bit_buffer >> (buffered_bits & 31)) & 1) goto state_35;
    write8(nirvana_sext32(value8) + 43888 + (state_base + (nirvana_sext32(value11) + (nirvana_sext32(value11) << 7)) * 2), value33);
    ++value8;
    goto bb30;
state_35:;
    write32(state_base + 8, 35);
    if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    --buffered_bits;
    write32(state_base + 36, buffered_bits);
    value33 = (bit_buffer >> (buffered_bits & 31)) & 1 ? (value33 + UINT64_C(0xffffffff)) & UINT64_C(0xffffffff) : ((uint64_t)value33 + 1) & UINT64_C(0xffffffff);
    goto bb23;
bb323:;
    write32(frame_base + 24, value75);
    return_code = 0;
    goto write_state;
bb159:;
    write32(state_base + 3176, 0);
state_20:;
    write32(state_base + 8, 20);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    uint32_t value69 = read32(state_base + 3176);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    write32(state_base + 3176, ((uint64_t)value69 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_21:;
    write32(state_base + 8, 21);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    uint32_t value73 = read32(state_base + 3176);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    write32(state_base + 3176, ((uint64_t)value73 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_22:;
    write32(state_base + 8, 22);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    uint32_t value72 = read32(state_base + 3176);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    write32(state_base + 3176, ((uint64_t)value72 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
state_23:;
    write32(state_base + 8, 23);
    if (!ensure_bits(m, state_base, &buffered_bits, 8)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    uint32_t value68 = read32(state_base + 3176);
    buffered_bits -= 8;
    write32(state_base + 36, buffered_bits);
    write32(state_base + 3176, ((uint64_t)value68 << 8) | (uint8_t)(bit_buffer >> (buffered_bits & 31)));
    goto state_24;
bb382:;
    value41 = nirvana_sext32(code_bits - read32(value14 + value41 * 4));
    value42 = value41;
    if (257 < (value41 & UINT64_C(0xffffffff))) goto set_result_neg4;
    value41 = read64(frame_base + 8);
    value32 = read32(value41 + value42 * 4);
    if (value32 <= 1) goto bb433;
    value41 = nirvana_sext32(read32(state_base + 7820));
    value42 = frame_base + 28;
    uint32_t value98 = read32(value42);
    write32(value42, (uint64_t)value98 + 1);
    uint32_t value99 = read32(frame_base + 28);
    value45 = read8(state_base + 3724 + value41);
    value56 = read8(state_base + 3468 + value45);
    value41 = state_base + 68 + (uint64_t)value56 * 4;
    uint32_t value100 = read32(value41);
    write32(value41, (uint64_t)value100 + value99);
    value45 = read8(state_base + 44);
    if (value45 != 0) goto bb414;
    if (nirvana_signed32(value99) <= 0) goto bb371;
    uint32_t value101 = read32(frame_base + 32);
    if (nirvana_signed32(value101) <= nirvana_signed32(value5)) goto set_result_neg4;
    value42 = read64(state_base + 3152) + nirvana_sext32(value5) * 4;
    for (;;) {
        value41 = frame_base + 28;
        uint32_t value102 = read32(value41) - 1;
        write32(value41, value102);
        write32(value42, value56);
        ++value5;
        if (value102 == 0) break;
        uint32_t value103 = read32(frame_base + 32);
        value42 += 4;
        if (value103 == value5) goto set_result_neg4;
    }
bb371:;
    uint32_t value92 = read32(frame_base + 64);
    if (value92 == value32) goto bb393;
    if (value32 <= 1) goto bb127;
    uint32_t value93 = read32(frame_base + 32);
    if (nirvana_signed32(value93) <= nirvana_signed32(value5)) goto set_result_neg4;
    value94 = value32 + UINT64_C(0xffffffff);
    value4 = read32(state_base + 7820);
    if (15 < value94) goto bb422;
    value45 = read8(state_base + 3724 + (((uint64_t)value4 + value94) & UINT64_C(0xffffffff)));
    write8(frame_base + 48, value45);
    if (value94 <= 3) goto bb379;
    uint32_t value125 = value32 + UINT64_C(0xfffffffe) + value4;
    uint32_t value132 = (uint64_t)1 - value4;
    for (;;) {
        uint32_t value95 = read32(state_base + 3721 + nirvana_sext32(value125));
        uint32_t value96 = value125 - 4;
        write32(state_base + 3724 + nirvana_sext32(value125 + UINT64_C(0xfffffffe)), value95);
        value125 = value96;
        if (!(3 < (((uint64_t)value132 + value96) & UINT64_C(0xffffffff)))) break;
    }
    value94 = (((value32 + UINT64_C(0xfffffffb)) & UINT64_C(0xffffffff)) >> 2) * UINT64_C(0xfffffffc) + (value32 + UINT64_C(0xfffffffb));
    if (value94 == 0) goto bb115;
bb379:;
    uint32_t value126 = (uint64_t)value94 + value4;
    for (;;) {
        uint32_t value97 = value126 + UINT64_C(0xffffffff);
        value45 = read8(state_base + 3724 + value97);
        write8(state_base + 3724 + value126, value45);
        uint32_t value133 = value97;
        if (value4 == value97) break;
        value126 = value133;
    }
bb115:;
    value45 = read8(frame_base + 48);
    write8(state_base + 3724 + nirvana_sext32(value4), value45);
bb116:;
    value45 = read8(frame_base + 48);
    value56 = read8(state_base + 3468 + value45);
    value41 = state_base + 68 + (uint64_t)value56 * 4;
    uint32_t value57 = read32(value41);
    write32(value41, (uint64_t)value57 + 1);
    value45 = read8(state_base + 44);
    value41 = nirvana_sext32(value5);
    if (value45 == 0) {
        value42 = read64(state_base + 3152);
        write32(value42 + value41 * 4, value56);
        goto bb118;
    }
    value42 = read64(state_base + 3160);
    write16(value42 + value41 * 2, value56);
bb118:;
    ++value5;
    if (value7 == 0) {
        value41 = frame_base + 16;
        uint32_t value58 = read32(value41);
        write32(value41, (uint64_t)value58 + 1);
        value41 = nirvana_sext32(read32(frame_base + 16));
        if (nirvana_signed32(value136) <= nirvana_signed32(value41)) goto set_result_neg4;
        value45 = read8(state_base + 7884 + value41);
        uint32_t value59 = nirvana_check_memory(&m, (uint64_t)152544, 16, 16, 1);
        value13 = read64(value59);
        value14 = read64((uint64_t)value59 + 8);
        write32(frame_base + 44, value45);
        uint32_t value60 = (uint64_t)value45 * 1032;
        uint32_t value61 = read32(state_base + 64012 + (uint64_t)value45 * 4);
        write32(frame_base + 36, value61);
        write64(frame_base + 8, state_base + 57820 + value60);
        value7 = 50;
        value13 += value16 + value60;
        value14 += value17 + value60;
    }
    bit_width = read32(frame_base + 36);
    --value7;
state_40:;
    write32(state_base + 8, 40);
    buffered_bits = read32(state_base + 36);
    if (!ensure_bits(m, state_base, &buffered_bits, bit_width)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    bit_offset = buffered_bits - bit_width;
    code_bits = (bit_buffer >> (bit_offset & 31)) & ((UINT32_C(1) << (bit_width & 31)) - 1);
bb54:;
    write32(state_base + 36, bit_offset);
    if (nirvana_signed32(bit_width) > 20) goto set_result_neg4;
    value41 = nirvana_sext32(bit_width);
    uint32_t value47 = read32(value13 + value41 * 4);
    if (nirvana_signed32(value47) >= nirvana_signed32(code_bits)) goto bb391;
    ++bit_width;
state_41:;
    write32(state_base + 8, 41);
    buffered_bits = read32(state_base + 36);
    if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    bit_offset = buffered_bits - 1;
    value45 = (bit_buffer >> (bit_offset & 31)) & 1;
    code_bits = ((uint64_t)code_bits << 1) | value45;
    value12 = value45;
    goto bb54;
bb391:;
    value41 = nirvana_sext32(code_bits - read32(value14 + value41 * 4));
    return_code = (uint32_t)-4;
    value42 = value41;
    if (257 < (value41 & UINT64_C(0xffffffff))) goto write_state;
    value41 = read64(frame_base + 8);
    value32 = read32(value41 + value42 * 4);
    goto bb371;
bb422:;
    uint32_t value112 = (uint64_t)value94 >> 4;
    uint32_t value113 = read32(state_base + 7820 + (uint64_t)value112 * 4);
    write32(frame_base + 56, value112);
    write64(frame_base + 72, value112);
    uint32_t value114 = value113 + ((uint64_t)value94 & 15);
    write32(frame_base + 68, value113);
    value45 = read8(state_base + 3724 + nirvana_sext32(value114));
    write8(frame_base + 48, value45);
    if (nirvana_signed32(value113) >= nirvana_signed32(value114)) goto bb424;
    write32(frame_base + 112, value7);
    value3 = nirvana_check_memory(&m, (frame_base + 96), 4, 1, 2);
    write32(value3, value11);
    write32(frame_base + 220, value4);
    write32(frame_base + 160, value5);
    value3 = nirvana_check_memory(&m, (frame_base + 216), 4, 1, 2);
    write32(value3, value15);
    value3 = nirvana_check_memory(&m, (frame_base + 192), 16, 16, 2);
    write64(value3, value13);
    write64(value3 + 8, value14);
    value3 = nirvana_check_memory(&m, (frame_base + 176), 16, 16, 2);
    write64(value3, value16);
    write64(value3 + 8, value17);
    value3 = nirvana_check_memory(&m, (frame_base + 208), 4, 1, 2);
    write32(value3, value9);
    value3 = nirvana_check_memory(&m, (frame_base + 144), 4, 1, 2);
    write32(value3, code_bits);
    value3 = nirvana_check_memory(&m, (frame_base + 128), 4, 1, 2);
    write32(value3, value12);
    value19 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 2);
    write32(value19, value8);
    return (struct nirvana_result){.pc = UINT64_C(0x1c341)};
bb424:;
    uint32_t value115 = read32(frame_base + 68);
    value41 = read64(frame_base + 72);
    write32(state_base + 7820 + value41 * 4, (uint64_t)value115 + 1);
    uint32_t value116 = read32(frame_base + 56);
    value42 = (uint64_t)value116 << 2;
    value41 = state_base + value42;
    value42 = state_base - 4 + value42 - (((value116 + UINT64_C(0xffffffff)) & UINT64_C(0xffffffff)) << 2);
    for (;;) {
        uint32_t value117 = read32(value41 + 7816);
        uint32_t value118 = read32(value41 + 7820) - 1;
        value41 -= 4;
        write32(value41 + 7824, value118);
        value45 = read8(state_base + 3724 + nirvana_sext32((uint64_t)value117 + 15));
        write8(state_base + 3724 + nirvana_sext32(value118), value45);
        if (value41 == value42) break;
    }
    uint32_t value119 = value4 + UINT64_C(0xffffffff);
    value45 = read8(frame_base + 48);
    write32(state_base + 7820, value119);
    write8(state_base + 3724 + nirvana_sext32(value119), value45);
    if (value119 != 0) goto bb116;
    write32(frame_base + 68, value5);
    value41 = state_base + 7880;
    value121 = state_base + 3723;
    value42 = 4095;
bb428:;
    uint64_t value120 = nirvana_sext32(read32(value41));
    write64(frame_base + 56, value121);
    uint64_t value128 = state_base + 3739 + value120;
    uint32_t value135 = value42;
    value121 += value120;
    for (;;) {
        value45 = read8(value128);
        write8(value128 - value120 - 15 + value42, value45);
        value45 = value121 == value128 - 1;
        --value128;
        if (!((uint64_t)value45 ^ 1)) break;
    }
    value121 = read64(frame_base + 56);
    write32(value41 - 4 + 4, (uint64_t)value135 - 15);
    value45 = value42 == 3855;
    value41 -= 4;
    value42 -= 16;
    if ((uint64_t)value45 ^ 1) goto bb428;
    value5 = read32(frame_base + 68);
    goto bb116;
bb127:;
    write32(frame_base + 40, 1);
    write32(frame_base + 28, UINT64_C(0xffffffff));
bb128:;
    uint32_t value62 = read32(frame_base + 40);
    value131 = (uint64_t)value62 * 2;
    if (value32 != 0) {
        value41 = frame_base + 28;
        uint32_t value123 = read32(value41);
        write32(value41, (uint64_t)value123 + value131);
        goto bb130;
    }
    value41 = frame_base + 28;
    uint32_t value63 = read32(value41);
    write32(value41, (uint64_t)value63 + value62);
bb130:;
    if (value7 == 0) {
        value41 = frame_base + 16;
        uint32_t value64 = read32(value41);
        write32(value41, (uint64_t)value64 + 1);
        value41 = nirvana_sext32(read32(frame_base + 16));
        if (nirvana_signed32(value136) <= nirvana_signed32(value41)) goto bb437;
        value45 = read8(state_base + 7884 + value41);
        uint32_t value65 = nirvana_check_memory(&m, (uint64_t)152544, 16, 16, 1);
        value13 = read64(value65);
        value14 = read64((uint64_t)value65 + 8);
        write32(frame_base + 44, value45);
        uint32_t value66 = (uint64_t)value45 * 1032;
        uint32_t value67 = read32(state_base + 64012 + (uint64_t)value45 * 4);
        write32(frame_base + 36, value67);
        write64(frame_base + 8, state_base + 57820 + value66);
        value7 = 50;
        value13 += value16 + value66;
        value14 += value17 + value66;
    }
    write32(frame_base + 40, value131);
    bit_width = read32(frame_base + 36);
    --value7;
    goto state_38;
bb437:;
    write32(frame_base + 40, value131);
    goto set_result_neg4;
bb393:;
    uint32_t value104 = read32(state_base + 56);
    if (nirvana_signed32(value104) < 0) goto set_result_neg4;
    if (nirvana_signed32(value104) >= nirvana_signed32(value5)) goto set_result_neg4;
    value16 = 0;
    for (;;) {
        uint32_t value105 = read32(state_base + 68 + value16 * 4);
        if (nirvana_signed32(value105) < 0) break;
        if (nirvana_signed32(value105) > nirvana_signed32(value5)) break;
        ++value16;
        if (value16 == 256) goto bb436;
    }
    return_code = (uint32_t)-4;
    value8 = value16;
    goto write_state;
bb436:;
    value19 = read64(state_base + 68);
    write32(state_base + 1096, 0);
    write64(state_base + 1100, value19);
    value19 = read64(state_base + 1084);
    write64(state_base + 2132 - 16, value19);
    return (struct nirvana_result){.pc = UINT64_C(0x1c514)};
bb414:;
    uint32_t value108 = read32(frame_base + 28);
    if (nirvana_signed32(value108) <= 0) goto bb371;
    uint32_t value109 = read32(frame_base + 32);
    if (nirvana_signed32(value109) <= nirvana_signed32(value5)) goto set_result_neg4;
    value42 = nirvana_sext32(value5) * 2 + read64(state_base + 3160);
    for (;;) {
        value41 = frame_base + 28;
        uint32_t value110 = read32(value41) - 1;
        write32(value41, value110);
        write16(value42, value56);
        ++value5;
        if (value110 == 0) goto bb371;
        uint32_t value111 = read32(frame_base + 32);
        value42 += 2;
        if (value111 == value5) goto set_result_neg4;
    }
bb433:;
    uint32_t value122 = read32(frame_base + 40);
    return_code = (uint32_t)-4;
    if (nirvana_signed32(value122) > 2097151) goto write_state;
    goto bb128;
bb92:;
    write32(frame_base + 24, 0);
bb93:;
    buffered_bits = read32(state_base + 36);
    value129 = value8;
state_29:;
    write32(state_base + 8, 29);
    if (!ensure_bits(m, state_base, &buffered_bits, 1)) goto bb326;
    bit_buffer = read32(state_base + 32);
    --buffered_bits;
    write32(state_base + 36, buffered_bits);
    if (!(((bit_buffer >> (buffered_bits & 31)) & 1) ^ 1)) {
        uint32_t value51 = read32(frame_base + 24);
        write8(state_base + 3196 + nirvana_sext32(((uint64_t)value129 << 4) + value51), 1);
    }
    value41 = frame_base + 24;
    uint32_t value52 = read32(value41);
    write32(value41, (uint64_t)value52 + 1);
    uint32_t value53 = read32(frame_base + 24);
    if (nirvana_signed32(value53) <= 15) goto state_29;
    value8 = value129;
    for (;;) {
        uint32_t value54 = (uint64_t)value8 + 1;
        value8 = value54;
        if (nirvana_signed32(value54) > 15) break;
        value45 = read8(state_base + 3452 + nirvana_sext32(value8));
        if (value45 != 0) goto bb92;
    }
    write32(state_base + 3192, 0);
    value41 = 0;
    uint32_t value130 = 0;
    for (;;) {
        value45 = read8(state_base + 3196 + value41);
        if (value45 != 0) {
            uint32_t value55 = (uint64_t)value130 + 1;
            write8(state_base + 3468 + nirvana_sext32(value130), value41);
            write32(state_base + 3192, value55);
            value130 = value55;
        }
        ++value41;
        if (value41 == 256) break;
    }
    if (value130 == 0) goto set_result_neg4;
    value15 = (uint64_t)value130 + 2;
state_30:;
    write32(state_base + 8, 30);
    buffered_bits = read32(state_base + 36);
    if (!ensure_bits(m, state_base, &buffered_bits, 3)) goto set_result_0;
    bit_buffer = read32(state_base + 32);
    buffered_bits -= 3;
    write32(state_base + 36, buffered_bits);
    value45 = (bit_buffer >> (buffered_bits & 31)) & 7;
    value30 = value45;
    if (value45 >= 2 && value45 <= 6) goto state_31;
    goto set_result_neg4;
bb326:;
    return_code = 0;
    value8 = value129;
    goto write_state;
bb369:;
    value41 = nirvana_sext32(code_bits - read32(value14 + value41 * 4));
    value42 = value41;
    if (257 < (value41 & UINT64_C(0xffffffff))) goto set_result_neg4;
    value41 = read64(frame_base + 8);
    value32 = read32(value41 + value42 * 4);
    goto bb371;
bb325:;
    write32(frame_base + 112, value5);
    write32(frame_base + 68, value7);
    value3 = nirvana_check_memory(&m, (frame_base + 144), 4, 1, 2);
    write32(value3, value15);
    value3 = nirvana_check_memory(&m, (frame_base + 128), 16, 16, 2);
    write64(value3, value13);
    write64(value3 + 8, value14);
    value3 = nirvana_check_memory(&m, (frame_base + 96), 4, 1, 2);
    write32(value3, value9);
    value3 = nirvana_check_memory(&m, (frame_base + 80), 4, 1, 2);
    write32(value3, code_bits);
    value3 = nirvana_check_memory(&m, (frame_base + 72), 4, 1, 2);
    write32(value3, value12);
    value3 = nirvana_check_memory(&m, (frame_base + 56), 4, 1, 2);
    write32(value3, value11);
    value19 = nirvana_check_memory(&m, (frame_base + 48), 4, 1, 2);
    write32(value19, value8);
    return (struct nirvana_result){.pc = UINT64_C(0x1bb37)};
bb3:;
    buffered_bits = read32(bit_state + 36);
    write32(bit_state + 64116, 0);
    value13 = nirvana_check_memory(&m, (bit_state + 64036), 16, 1, 2);
    write64(value13, 0);
    write64(value13 + 8, 0);
    value13 = nirvana_check_memory(&m, (bit_state + 64052), 16, 1, 2);
    write64(value13, 0);
    write64(value13 + 8, 0);
    value13 = nirvana_check_memory(&m, (bit_state + 64068), 16, 1, 2);
    write64(value13, 0);
    write64(value13 + 8, 0);
    value13 = nirvana_check_memory(&m, (bit_state + 64084), 16, 1, 2);
    write64(value13, 0);
    write64(value13 + 8, 0);
    value13 = nirvana_check_memory(&m, (bit_state + 64100), 16, 1, 2);
    write64(value13, 0);
    write64(value13 + 8, 0);
    write64(bit_state + 64136, 0);
    value13 = nirvana_check_memory(&m, (bit_state + 64120), 16, 1, 2);
    write64(value13, 0);
    write64(value13 + 8, 0);
    while (nirvana_signed32(buffered_bits) <= 7) {
        if (!refill_byte(m, state_base, input_stream, &buffered_bits)) goto bb362;
    }
    bit_buffer = read32(state_base + 32);
    buffered_bits -= 8;
    write32(frame_base + 36, 0);
    write32(state_base + 36, buffered_bits);
    write32(frame_base + 44, 0);
    write64(frame_base + 8, 0);
    write32(frame_base + 40, 0);
    write32(frame_base + 28, 0);
    write32(frame_base + 32, 0);
    write32(frame_base + 16, 0);
    write32(frame_base + 64, 0);
    write32(frame_base + 24, 0);
    bit_width = 0;
    value5 = 0;
    value7 = 0;
    value30 = 0;
    value33 = 0;
    value136 = 0;
    value32 = 0;
    value8 = 0;
    value9 = 0;
    code_bits = 0;
    value11 = 0;
    value12 = 0;
    value13 = 0;
    value14 = 0;
    value15 = 0;
    if ((uint8_t)(bit_buffer >> (buffered_bits & 31)) != 'B') goto set_result_neg5;
    goto state_11;
bb362:;
    write32(frame_base + 36, 0);
    write64(frame_base + 8, 0);
    write32(frame_base + 44, 0);
    write32(frame_base + 40, 0);
    write32(frame_base + 28, 0);
    write32(frame_base + 32, 0);
    write32(frame_base + 16, 0);
    write32(frame_base + 64, 0);
    write32(frame_base + 24, 0);
    return_code = 0;
    bit_width = 0;
    value5 = 0;
    value7 = 0;
    value30 = 0;
    value33 = 0;
    value136 = 0;
    value32 = 0;
    value8 = 0;
    value9 = 0;
    code_bits = 0;
    value11 = 0;
    value12 = 0;
    value13 = 0;
    value14 = 0;
    value15 = 0;
    goto write_state;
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
