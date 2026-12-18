"""Denominators and failure categories for the large-program development audit."""
import sys
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit_large_elf import checkpoint, failure_kind, function_catalog, sha256, summarize, verify_checkpoint
from check_large_elf_leaves import vectors, wrapper
import audit_module_entries


class LargeElfAuditTests(unittest.TestCase):
    def test_entry_result_and_resumable_c_have_independent_compile_records(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            exe = root / "program"
            exe.write_bytes(b"executable")
            project = dict(id=".", binary=exe.name, sha256=sha256(exe.read_bytes()),
                           entries=["one", "two"])
            manifest = root / "entries.json"
            manifest.write_text(json.dumps(dict(projects=[project])))
            output = root / "out"
            logs = set()

            def run(argv, stem, limit):
                self.assertEqual(limit, 30)
                self.assertNotIn(stem, logs)
                logs.add(stem)
                if argv[0] == "gcc":
                    self.assertTrue(str(argv[-3]).endswith("-c.stdout"))
                    self.assertIn(argv[-5], ("-O0", "-O2"))
                    if "one-module-result-c" in str(argv[-3]) and "-O2" in argv:
                        return dict(status="timeout")
                elif argv[-3] == "two" and argv[-1] == "module-locals-c":
                    return dict(status="failed")
                return dict(status="passed")

            argv = ["audit_module_entries.py", "--inputs", str(root), "--output", str(output),
                    "--nirvana", str(exe), "--manifest", str(manifest), "--check-result"]
            with mock.patch.object(sys, "argv", argv), \
                    mock.patch.object(audit_module_entries.subprocess, "check_output", return_value="version"), \
                    mock.patch.object(audit_module_entries, "command", side_effect=run), \
                    mock.patch("builtins.print"):
                audit_module_entries.main()
            report = json.loads((output / "report.json").read_text())
            self.assertEqual(report["schema"], "nirvana-large-module-probe-v2")
            one, two = report["cases"]
            self.assertEqual([s["status"] for s in one["compiles"]], ["passed", "passed"])
            self.assertEqual([s["status"] for s in one["result_compiles"]], ["passed", "timeout"])
            self.assertNotIn("compiles", two)
            self.assertEqual([s["status"] for s in two["result_compiles"]], ["passed", "passed"])
            self.assertEqual(len(logs), 12)

    def test_wrong_size_or_missing_entry_cannot_change_a_size_stratum(self):
        symbols = "1: 1234 2048 FUNC GLOBAL DEFAULT 1 large"
        with mock.patch.object(audit_module_entries.subprocess, "check_output", return_value=symbols):
            audit_module_entries.verify_sizes(dict(entries=["large"], symbol_bytes=[2048]), "elf")
            for names, sizes in [(["large"], [2047]), (["missing"], [2048]), (["large"], [])]:
                with self.assertRaisesRegex(ValueError, "entry size mismatch"):
                    audit_module_entries.verify_sizes(dict(entries=names, symbol_bytes=sizes), "elf")

    def test_module_probe_invalidates_rows_if_cargo_replaces_the_generator(self):
        for changed in [False, True]:
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                binary = root / "input" / "program"
                binary.parent.mkdir()
                binary.write_bytes(b"pinned ELF fixture")
                nirvana = root / "nirvana"
                nirvana.write_bytes(b"original generator")
                manifest = root / "manifest.json"
                manifest.write_text(json.dumps(dict(projects=[dict(
                    id="input", binary="program", sha256=sha256(binary.read_bytes()), entries=["entry"])])))
                output = root / "output"

                def execute(*args):
                    if changed:
                        nirvana.write_bytes(b"generator relinked by cargo test")
                    return dict(status="passed", stderr="")

                argv = ["audit_module_entries.py", "--inputs", str(root), "--output", str(output),
                        "--nirvana", str(nirvana), "--manifest", str(manifest)]
                with mock.patch.object(sys, "argv", argv), \
                        mock.patch.object(audit_module_entries.subprocess, "check_output", return_value="test"), \
                        mock.patch.object(audit_module_entries, "command", side_effect=execute), \
                        mock.patch("builtins.print"):
                    if changed:
                        with self.assertRaisesRegex(ValueError, "binary changed during evaluation"):
                            audit_module_entries.main()
                    else:
                        audit_module_entries.main()
                saved = json.loads((output / "report.json").read_text())
                if changed:
                    self.assertIn("invalidated", saved)
                    self.assertEqual(saved["cases"], [])
                else:
                    self.assertNotIn("invalidated", saved)
                    self.assertEqual(len(saved["cases"][0]["compiles"]), 2)

    def test_catalog_deduplicates_aliases_and_preserves_cold_regions(self):
        text = """
 1: 0000000000001000 16 FUNC GLOBAL DEFAULT 1 alpha
 2: 0000000000001000 16 FUNC GLOBAL DEFAULT 1 alias
 3: 0000000000002000 8 FUNC LOCAL DEFAULT 1 alpha.cold
 4: 0000000000000000 0 FUNC GLOBAL DEFAULT UND printf
 5: 0000000000003000 16 OBJECT GLOBAL DEFAULT 2 table
 6: 0000000000004000 0 FUNC GLOBAL DEFAULT 1 unsized
"""
        catalog = function_catalog(text)
        self.assertEqual(len(catalog), 2)
        self.assertEqual(catalog[0]["names"], ["alias", "alpha"])
        self.assertEqual(catalog[1]["symbol"], "alpha.cold")

    def test_partial_and_unattempted_rows_remain_in_denominator(self):
        passed = dict(status="passed", stderr="")
        failed = dict(status="failed", stderr="compiler rejected C")
        rows = [{}, {"ir": dict(status="timeout", stderr="")},
                {"ir": passed, "readable_c": passed, "compile_O0": passed, "compile_O2": failed},
                {"ir": passed, "readable_c": dict(status="budget_exhausted", stderr="deadline")}]
        counts, failures = summarize(rows)
        self.assertEqual(counts["total"], 4)
        self.assertEqual(counts["attempted"], 3)
        self.assertEqual(counts["not_attempted"], 1)
        self.assertEqual(counts["ir_passed"], 2)
        self.assertEqual(counts["readable_c_passed"], 1)
        self.assertEqual(counts["compile_O0_passed"], 1)
        self.assertEqual(counts.get("compile_O2_passed", 0), 0)
        self.assertEqual(sum(failures.values()) + counts["not_attempted"], 4)

    def test_catalog_limit_and_call_boundary_are_distinct(self):
        self.assertEqual(failure_kind(dict(status="failed", stderr="module function catalog exceeds 512 entries")), "resource_limit")
        self.assertEqual(failure_kind(dict(status="failed", stderr="call requires external effect model")), "call_boundary")
        self.assertEqual(failure_kind(dict(status="timeout", stderr="")), "timeout")
        self.assertEqual(failure_kind(dict(status="failed", stderr="x86 decode at 0x1000: unsupported opcode e8")), "direct_call_boundary")
        self.assertEqual(failure_kind(dict(status="failed", stderr="indirect call/jump or unsupported FF group")), "indirect_control_boundary")

    def test_leaf_wrapper_preserves_sysv_argument_order_and_checks_extra_registers(self):
        source = "/* input: input machine register 6 */\n/* count: input machine register 7 */\nuint64_t nirvana_readable(uint64_t input, uint64_t count) { return input + count; }"
        self.assertIn("nirvana_readable(a[1], a[0])", wrapper(source))
        self.assertIn("^ UINT64_C(1)", wrapper(source, corrupt=True))
        with self.assertRaisesRegex(ValueError, "extra register"):
            wrapper(source.replace("register 6", "register 4"))

    def test_leaf_inputs_are_reproducible_and_include_every_varint_length(self):
        cases = list(vectors("varint", 90))
        self.assertEqual(cases, list(vectors("varint", 90)))
        for index, (memory, _) in enumerate(cases[:9]):
            length = index + 1
            self.assertEqual(memory[16:16 + length - 1], bytes([0x80] * (length - 1)))
            self.assertLess(memory[16 + length - 1], 128)
        self.assertEqual(len(list(vectors("shift", 2048))), 2048)

    def test_checkpoint_replays_counts_and_rejects_changed_observations(self):
        passed = dict(status="passed", stderr="", stdout_bytes=10, stdout_sha256="test")
        rows = [dict(symbol="f", address=4096, size=16, ir=passed, readable_c=passed,
                     compile_O0=passed, compile_O2=passed),
                dict(symbol="g", address=4112, size=8)]
        report = dict(cases=[dict(binary_name="input", function_bytes=24, functions=rows)])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            checkpoint(report, root)
            self.assertNotIn(b"\r", (root / "observations.tsv").read_bytes())
            verified = verify_checkpoint(root / "checkpoint.json")
            self.assertEqual(verified["cases"][0]["counts"]["total"], 2)
            table = root / "observations.tsv"
            table.write_text(table.read_text().replace("\tpassed\t", "\tfailed\t", 1))
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                verify_checkpoint(root / "checkpoint.json")
            saved = json.loads((root / "checkpoint.json").read_text())
            saved["observations_sha256"] = sha256(table.read_bytes())
            (root / "checkpoint.json").write_text(json.dumps(saved))
            with self.assertRaisesRegex(ValueError, "stage counts"):
                verify_checkpoint(root / "checkpoint.json")


if __name__ == "__main__":
    unittest.main()
