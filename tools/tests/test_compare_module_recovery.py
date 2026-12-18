import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit_large_elf import sha256
from compare_module_recovery import FLAGS, LIMITS, MODES, compare


SOURCE = b"""#define _POSIX_C_SOURCE 200809L
#define NV_LOCAL_FRAME_DEPTH_CAP 256
/* function f at 0x1, size 2 */
static void nv_fn_f_1(struct nv_frame *f) {
    /* locals fallback: limit */
    /* goto fallback: budget */
    nv_step_0: ; /* 0x1 */
nv_resume: ;
    switch(s->pc) {
    case UINT64_C(1): goto nv_step_0;
    default: s->status=2; goto nv_exit;
    }

nv_exit: ;
    --f->depth;
}
int main(void) {
    return result;
}
"""
RESULT = b"""/* Entry-only region.
 Stop before RET at 0x1a (26) */
struct nirvana_result nirvana_readable(void) {
    return read32(10);
}
"""


def snapshot(root, manifest, *, timeout=False):
    root.mkdir()
    keys = json.loads(manifest.read_text())["projects"][0]["entries"]
    report = dict(schema="nirvana-large-module-probe-v2", manifest_sha256=sha256(manifest.read_bytes()),
                  nirvana_version="nirvana git=" + "a" * 40 + " source_dirty=false",
                  nirvana_sha256="cli", collector_sha256="collector", limits=LIMITS, compiler="gcc", cases=[])

    def record(cmd, stem, data, status):
        error = "/tmp/run/test.c: failure\n" if status == "failed" else ""
        (root / (stem + ".stdout")).write_bytes(data)
        (root / (stem + ".stderr")).write_text(error)
        return dict(command=cmd, status=status, exit_code={"passed": 0, "failed": 1, "timeout": None}[status],
                    stdout_sha256=sha256(data), stdout_bytes=len(data), seconds=0.1, stderr=error,
                    failure_kind=status)

    for name in keys:
        row = dict(binary="prog", binary_sha256="elf", symbol=name, outputs={})
        prefix = "example-" + name + "-"
        for mode, builds in MODES.items():
            cmd = ["nirvana", "prog", "--symbol", name, "--emit", mode]
            data = {"module-ir": b"ir", "module-result-c": RESULT, "module-locals-c": SOURCE}[mode]
            data = data.replace(b"function f at", f"function {name} at".encode())
            status = "failed" if name == "big" else "passed"
            if timeout and name == "f" and mode == "module-locals-c":
                status = "timeout"
            row["outputs"][mode] = record(cmd, prefix + mode, data, status)
            if not builds or status != "passed":
                continue
            row[builds] = []
            for opt in ("O0", "O2"):
                cmd = FLAGS + ["-" + opt, "-c", prefix + mode + ".stdout", "-o", "test.o"]
                log = prefix + ("result-" if mode == "module-result-c" else "") + opt
                compiled = "timeout" if mode == "module-result-c" and opt == "O2" and timeout else "passed"
                row[builds].append(dict(optimization=opt, **record(cmd, log, b"", compiled)))
        report["cases"].append(row)
    (root / "report.json").write_text(json.dumps(report))
    return report


class ModuleComparisonTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.a, self.b, self.manifest = [Path(tmp.name) / leaf for leaf in ("a", "b", "manifest.json")]
        project = dict(id="example", binary="prog", sha256="elf", entries=["f", "mid", "big"],
                       symbol_bytes=[1023, 1024, 4096])
        self.manifest.write_text(json.dumps(dict(projects=[project])))
        snapshot(self.a, self.manifest)
        self.report = snapshot(self.b, self.manifest, timeout=True)

    def test_keeps_all_cases_and_distinguishes_compile_timeout(self):
        result = compare(self.a, self.b, self.manifest)
        self.assertEqual(result["summary"]["total"], 3)
        self.assertEqual([s["total"] for s in result["strata"].values()], [1, 1, 1])
        self.assertEqual(result["summary"]["module-locals-c"]["generate"], dict(before=2, after=1, both=1))
        self.assertEqual(result["summary"]["module-result-c"]["O2"], dict(before=2, after=0, both=0))
        self.assertEqual(result["summary"], result["projects"]["example"])
        self.assertEqual(result["summary"]["module-result-c"]["compiled_pair"], dict(before=2, after=0, both=0))
        self.assertEqual(result["summary"]["module-result-c"]["measured"], dict(before=2, after=2, both=2))
        f, mid, big = result["cases"]
        self.assertEqual(f["after"]["module-locals-c"]["O0"]["status"], "not_attempted")
        self.assertEqual(f["after"]["module-result-c"]["O2"]["status"], "timeout")
        self.assertEqual(mid["before"]["module-locals-c"]["entry"]["resume_cases"], 1)
        self.assertTrue(mid["equal"]["module-result-c"]["boundaries"])
        self.assertTrue(mid["equal"]["module-locals-c"]["resume_pcs_sha256"])
        self.assertTrue(mid["equal"]["module-locals-c"]["module_resume_sha256"])
        self.assertEqual(big["equal"], {})
        self.assertEqual(big["after"]["module-ir"]["diagnostic"], "test.c: failure")

    def test_preserves_changed_ir_and_exit_as_differences(self):
        for mode, data in [("module-ir", b"changed"), ("module-result-c", RESULT.replace(b"RET", b"CALL"))]:
            item = self.report["cases"][0]["outputs"][mode]
            item.update(stdout_bytes=len(data), stdout_sha256=sha256(data))
            (self.b / ("example-f-" + mode + ".stdout")).write_bytes(data)
        (self.b / "report.json").write_text(json.dumps(self.report))
        changes = compare(self.a, self.b, self.manifest)["cases"][0]["equal"]
        self.assertFalse(changes["module-ir"]["sha256"])
        self.assertFalse(changes["module-ir"]["debug_tokens"])
        self.assertFalse(changes["module-result-c"]["boundaries"])

    def test_ir_normalization_preserves_symbols_values_and_record_order(self):
        header = b'function name  here at 0x1, 2 bytes\nimport "a, b" at 0x10\n'
        first = b"Core(\n    IrInstruction {\n        address: 12,\n        assignments: [],\n    },\n)\n"
        compact = b"Core(IrInstruction { address: 12, assignments: [] })\n"
        last = b"Return { address: 13, size: 1, extra_pop: 0 }\n"

        def replace(root, data):
            report = json.loads((root / "report.json").read_text())
            report["cases"][0]["outputs"]["module-ir"].update(
                stdout_bytes=len(data), stdout_sha256=sha256(data))
            (root / "example-f-module-ir.stdout").write_bytes(data)
            (root / "report.json").write_text(json.dumps(report))

        replace(self.a, header + first + last)
        for data, equal in [
            (header + compact + last, True),
            (header.replace(b"  ", b" ") + compact + last, False),
            (header.replace(b"a, b", b"a,b") + compact + last, False),
            (header + compact.replace(b"12", b"22") + last, False),
            (header + last + compact, False),
            (header + compact.replace(b"12", b"1 2") + last, None),
            (header + compact.replace(b"12", b'"12"') + last, None),
        ]:
            replace(self.b, data)
            changes = compare(self.a, self.b, self.manifest)["cases"][0]["equal"]["module-ir"]
            self.assertFalse(changes["sha256"])
            self.assertIs(changes.get("debug_tokens"), equal)

    def test_resume_fingerprint_ignores_order_but_detects_replaced_pc_in_callee(self):
        def rewrite(root, case_pc, *, reverse=False, callee=False):
            report = json.loads((root / "report.json").read_text())
            entry = SOURCE.replace(b"function f at", b"function mid at")
            extra = f"    nv_step_1: ; /* {case_pc:#x} */\n".encode()
            first = b"    case UINT64_C(1): goto nv_step_0;\n"
            other = f"    case UINT64_C({case_pc}): goto nv_step_1;\n".encode()
            changed = entry.replace(b"size 2", b"size 4").replace(b"nv_resume: ;", extra + b"nv_resume: ;")
            changed = changed.replace(first, other + first if reverse else first + other)
            if callee:
                body = changed[changed.index(b"/* function"):changed.index(b"int main")]
                body = body.replace(b"mid at 0x1", b"callee at 0x4").replace(b"nv_fn_f_1", b"nv_fn_callee_4")
                body = body.replace(b"/* 0x1 */", b"/* 0x4 */").replace(b"UINT64_C(1)", b"UINT64_C(4)")
                changed = entry.replace(b"int main", body + b"int main")
            row = report["cases"][1]["outputs"]["module-locals-c"]
            row.update(stdout_bytes=len(changed), stdout_sha256=sha256(changed))
            (root / "example-mid-module-locals-c.stdout").write_bytes(changed)
            (root / "report.json").write_text(json.dumps(report))

        for callee in (False, True):
            pc = 5 if callee else 2
            rewrite(self.a, pc, callee=callee)
            for offset in (0, 1):
                rewrite(self.b, pc + offset, reverse=True, callee=callee)
                checks = compare(self.a, self.b, self.manifest)["cases"][1]["equal"]["module-locals-c"]
                self.assertTrue(checks["pc"] and checks["resume_cases"])
                self.assertEqual(checks["resume_pcs_sha256"], callee or offset == 0)
                self.assertEqual(checks["module_resume_sha256"], offset == 0)

    def test_rejects_wrong_output_file(self):
        (self.b / "example-mid-module-locals-c.stdout").write_text("different")
        with self.assertRaisesRegex(ValueError, "archived output mismatch"):
            compare(self.a, self.b, self.manifest)

    def test_rejects_incompatible_or_incomplete_archives(self):
        for change in [
            lambda r: r.update(compiler="other"),
            lambda r: r.update(collector_sha256="other"),
            lambda r: r.update(nirvana_version="unknown"),
            lambda r: r["cases"].pop(),
            lambda r: r["cases"][0].update(binary_sha256="other"),
            lambda r: r["cases"][0]["outputs"]["module-ir"]["command"].append("--extra"),
            lambda r: r["cases"][1]["compiles"].pop(),
            lambda r: r["cases"][1]["compiles"][0]["command"].remove("-Werror"),
            lambda r: r["cases"][0]["outputs"]["module-ir"].update(exit_code=1),
            lambda r: r["cases"][2].update(result_compiles=[]),
        ]:
            report = json.loads(json.dumps(self.report))
            change(report)
            (self.b / "report.json").write_text(json.dumps(report))
            with self.assertRaises(ValueError):
                compare(self.a, self.b, self.manifest)
