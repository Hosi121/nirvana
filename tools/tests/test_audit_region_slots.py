"""Only count operations in the function and keep each original table slot."""
import contextlib
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import audit_region_slots as audit


def table():
    return {"schema": "nirvana-jump-tables-v1",
            "tables": [dict(branch=10, table=32, width=4,
                            entries=[dict(address=32, target=16), dict(address=36, target=16)])]}


SOURCE = b"""/* Start at 0x10 with live inputs after dispatch at 0xa.
   Stop before shared continuation at 0x1a (26). */
/* input_stream: input machine register 11 */
#define write8(a,b) write(a,b)
uint64_t nirvana_readable(uint64_t input_stream) {
    /* goto bogus; read8(42) */
    while (read32(input_stream)) {
        write8(input_stream, 'Z');
        if (read8(input_stream)) goto done;
    }
done:
    return 26;
}
#undef write8
"""


class RegionSlots(unittest.TestCase):
    def test_nested_refill_sites_include_reloads_and_leave_cached_calls_direct(self):
        refill = b"""static inline int refill_byte(int x) {
    write32(x, read8(x));
    return 1;
}
"""
        ensure = b"""static inline int ensure_bits(int x) {
    while (x--) {
        if (!refill_byte(read64(x))) return 0;
    }
    return 1;
}
"""
        direct = b"    refill_byte(0);\n"
        caller = SOURCE.replace(b"    while", direct + b"""    /* ensure_bits(3) */
    ensure_bits(1);
    ensure_bits(2);
    while""")
        code = caller.replace(b"uint64_t nirvana_readable", refill + ensure + b"uint64_t nirvana_readable")
        for sample, calls in [(code, 3), (code.replace(direct, b""), 2)]:
            row = audit.measure(sample, 16, 10)
            self.assertEqual(row["refill"]["calls"], calls)
            self.assertEqual(row["ensure"], dict(calls=2, lines=6, bytes=len(ensure)-1,
                                                  reads=1, writes=0))
            self.assertEqual((row["conditional"], row["expanded_conditional"]), (2, 3))
            self.assertEqual((row["reads"], row["writes"]), (4 + calls, 1 + calls))
            self.assertEqual(row["lines"], row["refill"]["caller_lines"] + 10)
        for invalid in (code.replace(ensure, b""), code.replace(refill, b""),
                        code.replace(ensure, ensure * 2), code.replace(b"read64(x)", b"x"),
                        code.replace(b"while (x--)", b"if (x--)"),
                        code.replace(b"read64(x)", b"read64(x) + read32(x)"),
                        code.replace(b"refill_byte(read64(x))", b"ensure_bits(read64(x))"),
                        code.replace(b"read8(x)", b"ensure_bits(x)")):
            with self.assertRaises(ValueError):
                audit.measure(invalid, 16, 10)

    def test_shared_refill_costs_one_body_and_all_call_site_effects(self):
        helper = b"""static inline int refill_byte(int x) {
    write32(x, read8(x));
    return 1;
}
"""
        caller = SOURCE.replace(b"    while", b"""    /* refill_byte(0) */
    refill_byte(1);
    refill_byte(2);
    while""")
        code = caller.replace(b"uint64_t nirvana_readable", helper + b"uint64_t nirvana_readable")
        row = audit.measure(code, 16, 10)
        self.assertEqual((row["lines"], row["reads"], row["writes"]), (16, 4, 3))
        self.assertEqual(row["refill"], dict(calls=2, lines=4, bytes=len(helper)-1, reads=1,
                                             writes=1, caller_lines=12))
        for invalid in (caller, code.replace(helper, helper * 2),
                        code.replace(b"return 1;", b"return refill_byte(3);")):
            with self.assertRaises(ValueError):
                audit.measure(invalid, 16, 10)

    def test_entry_views_are_separate_from_slot_counts_and_require_own_signature(self):
        pc = SOURCE.replace(b"Start at 0x10 with live inputs after dispatch at 0xa.", b"Entry-only region.")
        pc = pc.replace(b"    while", b"    uint32_t value3;\n    while")
        result = pc.replace(b"uint64_t nirvana_readable(", b"struct nirvana_result nirvana_readable(")
        for data, full in [(SOURCE, False), (result, False), (pc, True)]:
            with self.assertRaises(ValueError):
                audit.measure(data, result=full)

        def command(argv, stem, seconds):
            self.assertEqual(seconds, 30)
            if "--emit" in argv:
                data = {"module-jumps": json.dumps(table()).encode(), "module-region-c": pc,
                        "module-result-c": result}[argv[argv.index("--emit") + 1]]
                stem.with_suffix(".stdout").write_bytes(SOURCE if "--region-slot" in argv else data)
            elif "-O2" in argv and out / "result.c" in argv:
                return dict(status="timeout")
            return dict(status="passed")

        with TemporaryDirectory() as tmp, patch.object(audit, "command", command), \
                patch.object(audit.subprocess, "check_output", return_value="test"), \
                contextlib.redirect_stdout(io.StringIO()):
            source = Path(tmp) / "fake"
            source.write_bytes(b"unit")
            out = Path(tmp) / "result"
            report = audit.audit(source, "test", audit.sha256(b"unit"), source, out, check_entry=True)
            self.assertEqual(report["summary"]["lines"], 18)
            self.assertEqual(report["summary"]["stages"]["O2"], {"passed": 2})
            self.assertEqual(report["entry"]["pc"]["bare_declarations"], 1)
            self.assertEqual(report["entry"]["result"]["O2"]["status"], "timeout")
            self.assertEqual((out / "entry.c").read_bytes(), pc)
            self.assertEqual((out / "result.c").read_bytes(), result)
            self.assertEqual(report["entry"]["result"]["sha256"], audit.sha256(result))

    def test_entry_and_function_counts(self):
        result = audit.measure(SOURCE, 16, 10)
        self.assertEqual(result["parameters"], [11])
        self.assertEqual(result["boundaries"], [["shared continuation", "0x1a"]])
        self.assertEqual([result[k] for k in ("reads", "writes", "conditional", "forever", "goto", "lines")],
                         [2, 1, 1, 0, 1, 9])
        for source in (SOURCE.replace(b"0xa.", b"0xb."), SOURCE.replace(b"(26)", b"(25)"),
                       SOURCE.replace(b"\n}\n", b"")):
            with self.assertRaises(ValueError):
                audit.measure(source, 16, 10)

    def test_holes_and_multiple_tables_are_ambiguous(self):
        data = table()
        data["tables"][0]["entries"][1]["address"] += 4
        with self.assertRaisesRegex(ValueError, "noncontiguous"):
            audit.table_from(json.dumps(data))
        data["tables"] *= 2
        with self.assertRaisesRegex(ValueError, "single"):
            audit.table_from(json.dumps(data))

    def test_duplicate_destinations_and_failures_stay_in_the_denominator(self):
        def command(argv, stem, seconds):
            self.assertEqual(seconds, 30)
            if "--emit" in argv:
                if "module-jumps" in argv:
                    stem.with_suffix(".stdout").write_text(json.dumps(table()))
                elif argv[-1] == "1":
                    stem.with_suffix(".stdout").write_bytes(SOURCE)
                else:
                    return dict(status="failed")
            elif "-O2" in argv:
                return dict(status="timeout")
            return dict(status="passed")

        with TemporaryDirectory() as tmp, patch.object(audit, "command", command), \
                patch.object(audit.subprocess, "check_output", return_value="test"), \
                contextlib.redirect_stdout(io.StringIO()):
            source = Path(tmp) / "fake"
            source.write_bytes(b"unit")
            out = Path(tmp) / "result"
            result = audit.audit(source, "test", audit.sha256(b"unit"), source, out)
            self.assertEqual(result, json.loads((out / "report.json").read_text()))
            self.assertEqual([row["entry"] for row in result["rows"]], [16, 16])
            self.assertEqual(result["summary"]["slots"], 2)
            self.assertEqual(result["summary"]["measured"], 1)
            self.assertEqual(result["summary"]["stages"]["O2"], {"timeout": 1, "not_attempted": 1})
            self.assertEqual((out / "s1.c").read_bytes(), SOURCE)
            self.assertFalse((out / "s0.c").exists())
            with self.assertRaisesRegex(ValueError, "empty directory"):
                audit.audit(source, "test", audit.sha256(b"unit"), source, out)

    def test_generator_change_invalidates_measurement(self):
        with TemporaryDirectory() as tmp, patch.object(audit.subprocess, "check_output", return_value="test"):
            root = Path(tmp)
            binary = root / "elf"
            cli = root / "cli"
            binary.write_bytes(b"input")
            cli.write_bytes(b"before")

            def change(*_):
                cli.write_bytes(b"after")
                return dict(status="passed")

            with patch.object(audit, "command", change), self.assertRaisesRegex(ValueError, "changed"):
                audit.audit(binary, "test", audit.sha256(b"input"), cli, root / "result")
            self.assertIn("invalidated", json.loads((root / "result/report.json").read_text()))
