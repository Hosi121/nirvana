import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import audit_region_slots as audit
from compare_region_slots import compare


def snapshot(root, *, extra="", read="read32(10)"):
    root.mkdir()
    flags = ["gcc", "-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"]

    def record(file, data, mode, *args):
        (root / file).write_bytes(data)
        return dict(command=["nirvana", "fixture", "--symbol", "f", "--emit", mode, *args],
                    status="passed", exit_code=0, stdout_bytes=len(data), stdout_sha256=audit.sha256(data))

    def row(slot=None, result=False):
        entry = 16 if slot is not None else None
        name, options = ("result.c" if result else "entry.c"), []
        header = "Entry-only region."
        if slot is not None:
            name, options = f"s{slot}.c", ["--region-slot", str(slot)]
            header = "Start at 0x10 with live inputs after dispatch at 0xa."
        ty = "struct nirvana_result" if result else "uint64_t"
        data = (f"/* {header}\n Stop before RET at 0x1a (26) */\n"
                f"{ty} nirvana_readable(void) {{\n{extra}    return {read};\n}}\n").encode()
        mode = "module-result-c" if result else "module-region-c"
        item = dict(generate=record(name, data, mode, *options), sha256=audit.sha256(data),
                    **audit.measure(data, entry, 10, result=result))
        if entry is not None:
            item.update(slot=slot, entry=entry)
        for opt in ("O0", "O2"):
            item[opt] = dict(status="passed", exit_code=0,
                             command=[*flags, f"-{opt}", "-c", name, "-o", "foo.o"])
        return item

    jumps = json.dumps(dict(schema="nirvana-jump-tables-v1", tables=[dict(
        branch=10, table=32, width=4, entries=[dict(address=32, target=16), dict(address=36, target=16)])]))
    report = dict(schema="nirvana-region-slots-v1", elf_sha256="elf", compiler="gcc", symbol="f",
                  limits=dict(saved_c_bytes=16384), collector_sha256="collector", nirvana_sha256="binary",
                  nirvana_version="nirvana git=" + "b" * 40 + " source_dirty=false",
                  table_result=record("jumps.json", jumps.encode(), "module-jumps"),
                  entry=dict(pc=row(), result=row(result=True)), rows=[row(0), row(1)])
    (root / "report.json").write_text(json.dumps(report))
    return report


class ComparisonTests(unittest.TestCase):
    def test_recounts_all_files_including_duplicate_targets(self):
        with TemporaryDirectory() as tmp:
            old, new = Path(tmp) / "old", Path(tmp) / "new"
            snapshot(old, extra="    /* read8(2) */\n")
            snapshot(new)
            report = compare(old, new)
            self.assertEqual(report["contract"]["slots"]["count"], 2)
            self.assertEqual(report["contract"]["slots"]["reads"], 2)
            self.assertEqual(report["before"]["pc"]["lines"], 4)
            self.assertEqual(report["after"]["pc"]["lines"], 3)
            self.assertEqual(report["after"]["slots"]["lines"], 6)
            (new / "s1.c").write_text("altered")
            with self.assertRaisesRegex(ValueError, "s1.c"):
                compare(old, new)

    def test_incompatible_measurements_and_failed_stages_are_rejected(self):
        with TemporaryDirectory() as tmp:
            old = Path(tmp) / "old"
            snapshot(old)
            for i in range(9):
                new = Path(tmp) / str(i)
                report = snapshot(new, read="1" if i == 0 else "read32(10)")
                if i == 1:
                    report["rows"].pop()
                if i == 2:
                    report["entry"]["pc"]["O2"]["status"] = "timeout"
                if i == 3:
                    report["entry"]["result"]["goto"] += 1
                if i == 4:
                    report["limits"]["saved_c_bytes"] += 1
                if i == 5:
                    report["elf_sha256"] = "another"
                if i == 6:
                    report["rows"][1]["generate"]["command"][-1] = "0"
                if i == 7:
                    report["rows"][0]["O0"]["command"].remove("-Werror")
                if i == 8:
                    report["nirvana_version"] = "dirty"
                (new / "report.json").write_text(json.dumps(report))
                with self.assertRaises(ValueError, msg=f"case {i}"):
                    compare(old, new)
