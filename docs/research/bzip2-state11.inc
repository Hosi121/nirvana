        nv_step_1371: if (!nv_begin_step(f, 0x1b19c)) return;
        {
            const int32_t buffered_bits = nirvana_signed32(v_39); /* inferred: r[3]+0x24, load 0x1b150, store 0x1b17e */
            nv_pending = buffered_bits > 7;
        }
        nv_cmp32(r, v_39, 7);
        nv_step_1372: if (!nv_begin_step(f, 0x1b19f)) return;
        if (nv_pending) { break; }
        nv_step_1354: if (!nv_begin_step(f, 0x1b160)) return;
        v_71 = r[0] = r[21] = nirvana_load(&m, v_26 + 8, 4);
        nv_step_1355: if (!nv_begin_step(f, 0x1b164)) return;
        {
            const uint32_t input_remaining = (uint32_t)v_71; /* inferred: r[10]+0x8, load 0x1b160, store 0x1b192 */
            nv_pending = input_remaining == 0;
        }
        nv_test32(r, v_71);
        nv_step_1356: if (!nv_begin_step(f, 0x1b166)) return;
        if (nv_pending) { goto nv_step_1930_result_i32_0; }
        nv_step_1357: if (!nv_begin_step(f, 0x1b16c)) return;
        input_cursor = r[2] = r[21] = nirvana_load(&m, v_26, 8);
        nv_step_1358: if (!nv_begin_step(f, 0x1b16f)) return;
        bit_buffer = r[7] = r[21] = nirvana_load(&m, v_1 + 32, 4);
        nv_step_1359: if (!nv_begin_step(f, 0x1b172)) return;
        new_bit_count = r[1] = nv_add32(r, (uint32_t)v_39, 8);
        nv_step_1360: if (!nv_begin_step(f, 0x1b175)) return;
        remaining_bytes = r[0] = nv_sub32(r, (uint32_t)v_71, 1);
        nv_step_1361: if (!nv_begin_step(f, 0x1b178)) return;
        input_byte = r[6] = nirvana_load(&m, input_cursor, 1);
        nv_step_1362: if (!nv_begin_step(f, 0x1b17b)) return;
        shifted_buffer = r[7] = nv_shl32(r, (uint32_t)bit_buffer, 8);
        nv_step_1363: if (!nv_begin_step(f, 0x1b17e)) return;
        nirvana_store(&m, v_1 + 36, 4, r[21] = (uint32_t)new_bit_count);
        nv_step_1364: if (!nv_begin_step(f, 0x1b181)) return;
        next_cursor = r[2] = nv_add64(r, input_cursor, 1);
        nv_step_1365: if (!nv_begin_step(f, 0x1b185)) return;
        refilled_buffer = r[6] = nv_or32(r, (uint32_t)input_byte, (uint32_t)shifted_buffer);
        nv_step_1366: if (!nv_begin_step(f, 0x1b187)) return;
        nirvana_store(&m, v_1 + 32, 4, r[21] = (uint32_t)refilled_buffer);
        nv_step_1367: if (!nv_begin_step(f, 0x1b18a)) return;
        {
            const uint32_t updated_word = nv_add_mem32(r, m, v_26 + 12, 1); /* zero test at 0x1b196 */
            nv_pending = updated_word != 0;
        }
        nv_step_1368: if (!nv_begin_step(f, 0x1b18f)) return;
        nirvana_store(&m, v_26, 8, r[21] = next_cursor);
        nv_step_1369: if (!nv_begin_step(f, 0x1b192)) return;
        nirvana_store(&m, v_26 + 8, 4, r[21] = (uint32_t)remaining_bytes);
        nv_step_1370: if (!nv_begin_step(f, 0x1b196)) return;
        {
            v_39 = new_bit_count;
        }
        if (nv_pending) { continue; }
        nv_step_2023: if (!nv_begin_step(f, 0x1bd50)) return;
        nv_add_mem32(r, m, v_26 + 16, 1);
        nv_step_2024: if (!nv_begin_step(f, 0x1bd55)) return;
    }
