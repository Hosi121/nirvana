"""Synthetic controls for the module_readable.rs text format."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compare_module_recovery import recount
from profile_module_c import profile, span


PREFIX = """#define _POSIX_C_SOURCE 200809L
#define NV_LOCAL_FRAME_DEPTH_CAP 256
"""
EXIT = """    default: s->status=2; goto nv_exit;
    }

nv_exit: ;
    --f->depth;
}
"""
FALLBACK = r"""/* function a\x2fb at 0x1, size 2 */
static void nv_fn_a_b_1(struct nv_frame *f) {
    /* locals fallback: value\x2flimit */
    /* goto fallback: budget */
    nv_step_0: ; /* 0x1 */
nv_resume: ;
    switch(s->pc) {
    case UINT64_C(1): goto nv_step_0;
""" + EXIT
BODY = """/* function long at 0x10, size 4 */
static void nv_fn_long_10(struct nv_frame *f) {
    /* 1 register-only steps outside the direct CFG */
    /* goto fallback: loop */
    nv_step_0: ; /* 0x10 */
    v_1 = r[3];
    nv_step_1: ; /* 0x11 */
    nv_step_2: ; /* 0x12 */
nv_resume: ;
    v_1 = r[2];
    switch(s->pc) {
    case UINT64_C(16):
        v_1 = r[3];
        phi_tmp = r[0];
        goto nv_step_0;
    case UINT64_C(17):
        phi_tmp = r[0];
        goto nv_step_1;
    case UINT64_C(18): goto nv_step_2;
""" + EXIT
MAIN = """int main(void) {
    return result;
}
"""
SOURCE = PREFIX + FALLBACK + BODY + MAIN


class ProfileTests(unittest.TestCase):
    def test_placed_cases_require_matching_targets_and_direct_footer_entries(self):
        arm = """    switch (nv_key_0) {
    case UINT64_C(2):
    case UINT64_C(7):
        if (nv_target != UINT64_C(0x12)) break;
        nv_step_2: if (!nv_begin_step(f, 0x12)) return;
        goto nv_exit;
    }"""
        source = SOURCE.replace("    nv_step_2: ; /* 0x12 */", arm)
        row = profile(source.encode())["functions"][0]
        line = source.splitlines().index("        if (nv_target != UINT64_C(0x12)) break;") + 1
        self.assertEqual(row["placed_cases"], [dict(keys=[2, 7], pc="0x12", label="2", line=line)])
        self.assertEqual((row["body_step_gotos"], row["body_exit_gotos"]), (0, 1))
        reload = arm.replace("0x12", "0x11").replace("nv_step_2", "nv_step_1")
        for invalid in (source.replace("UINT64_C(7)", "UINT64_C(2)"),
                        source.replace("UINT64_C(0x12)", "UINT64_C(0x11)"),
                        source.replace("break;", "continue;"),
                        source.replace("    case UINT64_C(7):", "    other();"),
                        source.replace("    nv_step_1: ; /* 0x11 */", reload)):
            with self.assertRaises(ValueError):
                profile(invalid.encode())

    def test_entry_and_closure_resume_costs_are_distinct(self):
        metrics = recount(SOURCE.encode(), "a/b", "module-locals-c")
        self.assertEqual(metrics["module_functions"], 2)
        self.assertEqual(metrics["module_locals_fallback"], 1)
        self.assertEqual(metrics["resume_cases"], 1)
        self.assertEqual(metrics["module_resume_cases"], 4)
        self.assertEqual(metrics["resume_reloads"], 0)
        self.assertEqual(metrics["module_resume_reloads"], 4)
        self.assertEqual(metrics["module_repeated_resume_reloads"], 1)
        self.assertEqual(metrics["module_resume_defaults"], 1)
        self.assertGreater(metrics["module_resume_lines"], metrics["resume_lines"])

    def test_defaults_override_and_fallback(self):
        report = profile(SOURCE.encode())
        big, small = report["functions"]
        self.assertEqual(big["name"], "long")
        self.assertEqual(big["pc"], "0x10")
        self.assertEqual(big["lines"], BODY.count("\n"))
        self.assertEqual(big["start_line"], (PREFIX + FALLBACK).count("\n") + 1)
        self.assertIsNone(big["locals_fallback"])
        self.assertEqual(big["register_only_steps"], 1)
        self.assertEqual(big["register_only_pcs"], ["0x12"])
        self.assertEqual(SOURCE.splitlines()[big["resume_start_line"] - 1], "nv_resume: ;")
        self.assertEqual(big["most_repeated_reloads"],
                         [{"assignment": "phi_tmp = r[0];", "copies": 2}])
        self.assertEqual(big["resume_lines"], 13)
        self.assertEqual(big["resume_defaults"], 1)
        self.assertEqual(big["body_reloads"], 1)
        self.assertEqual(report["totals"]["body_reloads"], 1)
        self.assertEqual(big["resume_reloads"], 4)
        self.assertEqual(big["repeated_resume_reloads"], 1)
        self.assertEqual(small["name"], "a/b")
        self.assertEqual(small["locals_fallback"], "value/limit")
        self.assertEqual(small["goto_fallback"], "budget")
        self.assertEqual(small["register_only_steps"], 0)
        self.assertEqual(report["totals"]["steps"], 4)
        self.assertEqual(report["support_lines"], (PREFIX + MAIN).count("\n"))

    def test_duplicate_body_site_has_one_resume_case(self):
        source = PREFIX + """/* function duplicate at 0x1, size 2 */
static void nv_fn_duplicate_1(struct nv_frame *f) {
    nv_step_0: ; /* 0x1 */
    nv_step_1: ; /* 0x1 */
nv_resume: ;
    switch(s->pc) {
    case UINT64_C(1):
        v_0 = r[3];
        goto nv_step_0;
""" + EXIT + MAIN
        big = profile(source.encode())["functions"][0]
        self.assertEqual(big["steps"], 2)
        self.assertEqual(big["resume_cases"], 1)
        self.assertEqual(big["duplicate_steps"], 1)

    def test_only_repeated_structured_steps_can_omit_the_label(self):
        body = BODY.replace("    /* goto fallback: loop */\n", "")
        start = "nv_step_0: ; /* 0x10 */"
        guard = "if (!nv_begin_step(f, 0x10)) { return; }"
        repeated = "nv_step_0: " + guard + "\n    " + guard
        source = PREFIX + body.replace(start, repeated) + MAIN
        fn = profile(source.encode())["functions"][0]
        old = profile((PREFIX + body + MAIN).encode())["functions"][0]
        self.assertEqual(fn["resume_pcs_sha256"], old["resume_pcs_sha256"])
        self.assertEqual(fn["steps"], 4)
        self.assertEqual(fn["duplicate_steps"], 1)
        self.assertEqual(fn["body_budget_returns"], 2)
        self.assertEqual(fn["body_step_gotos"], 0)
        with self.assertRaisesRegex(ValueError, "unique step"):
            span(source.encode(), 0x10, 0x12)
        for change in (guard + "\n    nv_step_0: " + guard, repeated.replace("0x10", "0x20", 1),
                       repeated[:-1], repeated.replace("{ return; }", "return;"),
                       repeated + " /* field r[0]+0x10 (8 bytes) */",
                       "/* goto fallback: loop */\n    " + repeated):
            with self.subTest(change=change), self.assertRaises(ValueError):
                profile(source.replace(repeated, change).encode())

    def test_body_transfers_exclude_the_resume_switch(self):
        source = SOURCE.replace("    nv_step_1: ; /* 0x11 */", """    goto nv_resume;
    for (;;) {
        nv_step_1: ; /* 0x11 */
        if (r[1]) { goto nv_step_0; }
        if (r[2]) { goto nv_exit; }
    }""")
        result = profile(source.encode())
        big, small = result["functions"]
        self.assertEqual(big["partial_loop_heads"], ["0x11"])
        self.assertEqual(small["partial_loop_heads"], [])
        for name in ("body_step_gotos", "body_resume_gotos", "body_exit_gotos"):
            self.assertEqual(big[name], 1)
            self.assertEqual(small[name], 0)
            self.assertEqual(result["totals"][name], 1)

    def test_sequential_comparisons_exclude_initialization_and_reentry(self):
        source = SOURCE.replace("    v_1 = r[3];\n    nv_step_1:", """    int nv_pending = -1; (void)nv_pending;
    nv_pending = nirvana_signed32(v_39) > 7;
    nv_step_1:""").replace("    nv_step_2:", """    int const take = nv_pending < 0 ? !(r[17]) : nv_pending;
    nv_pending = -1;
    if (take) { goto nv_step_0; }
    nv_step_2:""")
        result = profile(source.encode())
        self.assertEqual(result["totals"]["direct_comparisons"], 1)
        big, small = result["functions"]
        self.assertEqual(small["comparisons"], [])
        line = source.splitlines().index("    nv_pending = nirvana_signed32(v_39) > 7;") + 1
        self.assertEqual(big["comparisons"], [
            dict(pc="0x10", branch_pc="0x11", line=line, condition="nirvana_signed32(v_39) > 7")
        ])
        for bad in (source.replace("    nv_pending = -1;", ""),
                    source.replace("    nv_pending = nirvana_signed32(v_39) > 7;", "")):
            with self.assertRaises(ValueError):
                profile(bad.encode())

    def test_stored_result_spans_only_declared_intervening_steps(self):
        source = SOURCE.replace("    nv_step_1: ; /* 0x11 */", """    const uint32_t updated_word = nv_add_mem32(r, m, v_1 + 12, 1); /* zero test at 0x12 */
    nv_pending = updated_word != 0;
    nv_step_1: ; /* 0x11 */""").replace("    nv_step_2: ; /* 0x12 */", """    nv_step_2: ; /* 0x12 */
    nv_pending = -1;""")
        row, = profile(source.encode())["functions"][0]["comparisons"]
        self.assertEqual((row["pc"], row["branch_pc"], row["intervening_pcs"]),
                         ("0x10", "0x12", ["0x11"]))
        self.assertEqual(row["condition"], "updated_word != 0")
        self.assertEqual(row["stored_result"], "nv_add_mem32(r, m, v_1 + 12, 1)")
        seed = "nv_pending = !(r[17]);"
        modern = (source.replace("nv_pending = -1;", "if (nv_pending) { goto nv_step_0; }")
                  .replace("        goto nv_step_1;", f"        {seed}\n        goto nv_step_1;")
                  .replace("18): goto", f"18): {seed} goto"))
        big = profile(modern.encode())["functions"][0]
        self.assertEqual(big["resume_predicates"], 2)
        self.assertEqual(big["body_step_gotos"], 1)
        self.assertEqual(big["resume_reloads"], 4)
        arm = modern.replace("if (nv_pending) { goto nv_step_0; }", "if (nv_pending) {\n"
                             "        nv_step_3: if (!nv_begin_step(f, 0x13)) return;\n    }")
        arm = arm.replace("    case UINT64_C(16):", "    case UINT64_C(19):\n"
                          "        goto nv_step_3;\n    case UINT64_C(16):")
        row = profile(arm.encode())["functions"][0]
        self.assertEqual(row["body_step_gotos"], 0)
        self.assertEqual(row["partial_ifs"], [dict(branch_pc="0x12", first_pc="0x13")])
        for bad in (modern.replace(f"{seed}\n", ""), modern.replace(f"{seed} goto", "goto"),
                    modern.replace("        goto nv_step_0;", f"        {seed}\n        goto nv_step_0;")):
            with self.assertRaises(ValueError):
                profile(bad.encode())
        for bad in (source.replace("at 0x12 */", "at 0x11 */"),
                    source.replace("at 0x12 */", "at 0x13 */"),
                    source.replace("updated_word !=", "other !="),
                    source.replace("nv_add_mem32", "nv_add_mem64"),
                    source.replace(" /* zero test at 0x12 */", "")):
            with self.assertRaises(ValueError):
                profile(bad.encode())

    def test_refill_definitions_differ_from_resume_copies(self):
        source = SOURCE.replace("    v_1 = r[3];\n    nv_step_1:", """    input_stream = r[9] = r[21] = nirvana_load(&m, v_3, 8);
    input_cursor_2 = r[2] = r[21] = nirvana_load(&m, input_stream, 8);
    nv_step_1:""").replace("phi_tmp = r[0];", "input_cursor_2 = r[2];")
        fn = profile(source.encode())["functions"][0]
        stream, entry = fn["refill_definitions"]
        self.assertEqual((stream["register"], stream["name"]), (9, "input_stream"))
        self.assertEqual((entry["pc"], entry["register"], entry["name"]),
                         ("0x10", 2, "input_cursor_2"))
        self.assertEqual(fn["resume_reloads"], 4)
        self.assertIn("nirvana_load", source.splitlines()[entry["line"] - 1])

    def test_inferred_operand_requires_both_field_accesses(self):
        source = SOURCE.replace("    nv_step_1: ; /* 0x11 */", """    nv_step_1: ; /* 0x11 */
    const int32_t buffered_bits = nirvana_signed32(v_3); /* inferred: r[5]+0xc, load 0x10, store 0x12 */
    nv_pending = buffered_bits > 7;""").replace("    nv_step_2: ; /* 0x12 */", """    nv_step_2: ; /* 0x12 */
    nv_pending = -1;""")
        row, = profile(source.encode())["functions"][0]["comparisons"]
        self.assertEqual(row["inferred_operand"], dict(
            name="buffered_bits", value="nirvana_signed32(v_3)", field="r[5]+0xc",
            load_pc="0x10", store_pc="0x12"))
        rhs = source.replace("buffered_bits > 7", "nirvana_signed32(v_5) <= buffered_bits")
        other, = profile(rhs.encode())["functions"][0]["comparisons"]
        self.assertEqual(other["inferred_operand"], row["inferred_operand"])
        alias = rhs.replace("load 0x10", "load 0x10 via r[7] (copy 0x11)")
        via, = profile(alias.encode())["functions"][0]["comparisons"]
        self.assertEqual(via["inferred_operand"]["copy_pc"], "0x11")
        self.assertEqual(via["inferred_operand"]["load_base"], "r[7]")
        for bad in (alias.replace("copy 0x11", "copy 0x13"),
                    rhs.replace("<= buffered_bits", "<= more_buffered_bits"),
                    rhs.replace("<= buffered_bits", "<= buffered_bits + 1"),
                    source.replace("store 0x12", "store 0x13"),
                    source.replace("load 0x10", "load 0x13"),
                    source.replace("buffered_bits >", "other >")):
            with self.assertRaises(ValueError):
                profile(bad.encode())

    def test_writeback_joins_results_and_retains_execution_order(self):
        steps = [
            ("0_result_i32_neg5", "/* eax = 0xfffffffb (i32 -5), writeback 0x3 if taken at 0x1 */"),
            ("1_result_i32_0", "/* eax = 0x0 (i32 0), writeback 0x3 */"),
            ("2_writeback", "/* writeback r[3]+0x0..0x13 (20 bytes, 2 stores), "
                            "r[0] to RET 0x5 on fallthrough */ /* field r[3]+0x10 (4 bytes) */"),
            ("3", "/* field r[3]+0x0 (16 bytes) */"),
            ("4", ""),
        ]
        body = "".join(f"    nv_step_{label}: ; /* {pc:#x} */\n    s->pc=UINT64_C({pc}); {note}\n"
                       for pc, (label, note) in enumerate(steps, 1))
        resume = "".join(f"    case UINT64_C({pc}): goto nv_step_{label};\n"
                         for pc, (label, _) in enumerate(steps, 1))
        source = (PREFIX + FALLBACK.split("    nv_step_0:")[0] + body
                  + "nv_resume: ;\n    switch(s->pc) {\n" + resume + EXIT + MAIN)
        block, = profile(source.encode())["functions"][0]["writebacks"]
        self.assertEqual([s["offset"] for s in block["fields"]], ["0x10", "0x0"])
        self.assertEqual([r["i32"] for r in block["results"]], [-5, 0])
        self.assertEqual(block["results"][0]["taken_at"], "0x1")
        self.assertNotIn("taken_at", block["results"][1])
        inline = "".join(f"    nv_step_{label}: if (!nv_begin_step(f, {pc:#x})) return; {note}\n"
                         for pc, (label, note) in enumerate(steps, 1))
        modern = source.replace(body, inline)
        current = profile(modern.encode())
        self.assertEqual(current["functions"][0]["writebacks"], [block])
        self.assertEqual(current["totals"]["body_budget_returns"], len(steps))
        self.assertEqual(current["totals"]["body_exit_gotos"], 0)
        with self.assertRaises(ValueError):
            profile(modern.replace("nv_begin_step(f, 0x1)", "nv_begin_step(f, 0x6)").encode())
        for bad in (source.replace("if taken at 0x1", "if taken at 0x9"),
                    source.replace("goto nv_step_2_writeback;", "goto nv_step_2;"),
                    source.replace("0xfffffffb", "0xfffffffa"),
                    source.replace("r[3]+0x10", "r[3]+0xf"),
                    source.replace("RET 0x5", "RET 0x6")):
            with self.assertRaises(ValueError):
                profile(bad.encode())

    def test_span_uses_emitted_order_and_complete_lines(self):
        # The second label has a lower address, as in a recovered loop.
        source = SOURCE.replace("    nv_step_1: ; /* 0x11 */", """    nv_step_1: if (!nv_begin_step(f, 0x11)) return;
    r[17] = r[16] == 0;
    goto nv_step_0;""").replace("0x11)", "0x8)").replace("UINT64_C(17)", "UINT64_C(8)")
        row, text = span(source.encode(), 0x10, 0x12)
        self.assertEqual(row["pcs"], ["0x10", "0x8"])
        self.assertEqual((row["steps"], row["lines"], row["bytes"]), (2, 5, len(text)))
        self.assertEqual((row["flag_assignments"], row["body_budget_returns"], row["body_step_gotos"]),
                         (1, 1, 1))
        self.assertEqual(text, "".join(source.splitlines(keepends=True)[row["start_line"]-1:row["end_line"]]))
        self.assertTrue(text.endswith("goto nv_step_0;\n"))
        for boundaries in [(0x1, 0x12), (0x12, 0x10), (0x10, 0x10), (0x9, 0x12)]:
            with self.assertRaises(ValueError):
                span(source.encode(), *boundaries)
        duplicate = source.replace("    v_1 = r[3];", "    nv_step_3: ; /* 0x10 */", 1)
        with self.assertRaises(ValueError):
            span(duplicate.encode(), 0x10, 0x12)

    def test_invalid_or_truncated(self):
        for source in ("int main(void) {}", PREFIX + MAIN, SOURCE[:-3],
                       SOURCE.replace("nv_resume: ;", "resume:"),
                       SOURCE.replace("v_1 = r[2];", "v_1 = other;"),
                       SOURCE.replace("goto nv_step_1;", "goto nv_step_0;"),
                       SOURCE.replace("case UINT64_C(17):", "case UINT64_C(16):"),
                       SOURCE.replace(EXIT, "", 1)):
            with self.subTest(source=source), self.assertRaises(ValueError):
                profile(source.encode())
