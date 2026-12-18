#!/usr/bin/env python3
"""Measure every table slot of one pinned entry. Execution is a separate gate."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_large_elf import command, sha256

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "tools/corpora/large-module-entries-v2.json"
SECONDS = 30
MAX_SLOTS = 256
MAX_SAVED_C = 32 << 20


def table_from(data):
    document = json.loads(data)
    if document.get("schema") != "nirvana-jump-tables-v1" or len(document["tables"]) != 1:
        raise ValueError("expected a single jump table")
    table, = document["tables"]
    if table["width"] not in (1, 2, 4, 8) or not 1 <= len(table["entries"]) <= MAX_SLOTS:
        raise ValueError("invalid or oversized table")
    for i, entry in enumerate(table["entries"]):
        if entry["address"] != table["table"] + i * table["width"]:
            raise ValueError(f"noncontiguous table slot {i}")
    return table


def executable(text):
    return re.sub(r"/\*.*?\*/|//[^\n]*|'(?:\\.|[^'\\])*'|\"(?:\\.|[^\"\\])*\"", " ", text, flags=re.S)


def memory_sites(text, operation):
    return len(re.findall(rf"\b{operation}(?:8|16|32|64)\(", text))


def calls_to(text, name):
    return len(re.findall(rf"\b{name}\s*\(", text))


def shared_bodies(header, caller):
    """Expand the two supported helper edges for static site counts only."""
    text = executable(caller)
    outer = calls_to(text, "ensure_bits")
    inner = calls_to(text, "refill_byte") + outer
    extra = {}
    bodies = []
    for name, key, calls in (("refill_byte", "refill", inner), ("ensure_bits", "ensure", outer)):
        matches = re.findall(rf"^static inline int {name}\(.*?^\}}", header, flags=re.S | re.M)
        if len(matches) != int(bool(calls)):
            raise ValueError(f"inconsistent {name} helper and calls")
        if not calls:
            continue
        helper, = matches
        clean = executable(helper)
        if calls_to(clean, "refill_byte") != 1 or calls_to(clean, "ensure_bits") != int(key == "ensure"):
            raise ValueError(f"unexpected call graph in {name}")
        reads, writes = (memory_sites(clean, op) for op in ("read", "write"))
        details = dict(calls=calls, lines=len(helper.splitlines()), bytes=len(helper.encode()),
                       reads=reads, writes=writes)
        if key == "refill":
            details["caller_lines"] = len(caller.splitlines())
        elif (calls_to(clean, "while") != 1 or calls_to(clean, "read64") != 1 or
              (reads, writes) != (1, 0)):
            raise ValueError("unexpected effects in ensure_bits")
        extra[key] = details
        bodies.append(helper)
    return "\n".join([*bodies, caller]), extra


def measure(data, entry=None, branch=None, *, result=False):
    """Include generated refill code once and count its memory sites per call.

    The expanded counts are static call sites, not dynamic accesses. Runtime
    support and macros are outside the measured code in every revision.
    """
    code = data.decode()
    ty = "struct nirvana_result" if result else "uint64_t"
    header, separator, rest = code.partition(f"{ty} nirvana_readable(")
    if entry is None:
        valid = header.startswith("/* Entry-only region.") and "after dispatch at" not in header
    else:
        valid = branch is not None and f"Start at {entry:#x} with live inputs after dispatch at {branch:#x}." in header
    if not separator or not valid:
        raise ValueError("missing or incorrect region entry")
    body, end, _ = rest.partition("\n}\n")
    if not end:
        raise ValueError("missing function end")
    body, extra = shared_bodies(header, separator + body + "\n}")
    lines = body.splitlines()
    text = executable(body)

    def expanded(operation):
        return memory_sites(text, operation) + sum(
            (item["calls"] - 1) * item[operation + "s"] for item in extra.values())

    conditional = calls_to(text, "while")
    repeated = extra.get("ensure", {}).get("calls", 1) - 1
    boundaries = re.findall(r"Stop before (.+?) at (0x[0-9a-f]+) \(([0-9]+)\)", header)
    if len(boundaries) != header.count("Stop before ") or any(int(pc, 16) != int(n) for _, pc, n in boundaries):
        raise ValueError("inconsistent exit metadata")
    return dict(lines=len(lines), bytes=len(body.encode()), max_line=max(map(len, lines)),
                goto=len(re.findall(r"\bgoto\s+", text)),
                switches=len(re.findall(r"\bswitch\s*\(", text)),
                cases=len(re.findall(r"\bcase\s+", text)),
                continues=len(re.findall(r"\bcontinue\s*;", text)),
                anonymous=len(re.findall(r"\bvalue\d+\b", text)),
                bare_declarations=len(re.findall(r"^\s*(?:u?int(?:8|16|32|64)_t)\s+\w+;", text, re.M)),
                reads=expanded("read"), writes=expanded("write"),
                forever=text.count("for (;;)"), conditional=conditional,
                expanded_conditional=conditional + repeated,
                parameters=[int(r) for r in re.findall(r": input machine register (\d+) \*/", header)],
                boundaries=[[kind, pc] for kind, pc, _ in boundaries], **extra)


def summary(rows):
    metrics = ("lines", "bytes", "goto", "reads", "writes", "forever", "conditional")
    stages = {stage: dict(Counter(row.get(stage, {}).get("status", "not_attempted") for row in rows))
              for stage in ("generate", "O0", "O2")}
    return dict(slots=len(rows), stages=stages,
                measured=sum("lines" in row for row in rows),
                listed_exits=sum(len(row.get("boundaries", [])) for row in rows),
                max_line=max((row.get("max_line", 0) for row in rows), default=0),
                **{key: sum(row.get(key, 0) for row in rows) for key in metrics})


def audit(binary, symbol, expected, cli, output, *, check_entry=False):
    if sha256(binary.read_bytes()) != expected:
        raise ValueError(f"input ELF identity mismatch: {binary}")
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError("use an empty directory for each measurement")
    report = dict(schema="nirvana-region-slots-v1", symbol=symbol, elf_sha256=expected,
                  nirvana_sha256=sha256(cli.read_bytes()), collector_sha256=sha256(Path(__file__).read_bytes()),
                  nirvana_version=subprocess.check_output([cli, "--version"], text=True).strip(),
                  compiler=subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
                  limits=dict(stage_seconds=SECONDS, address_space_bytes=1 << 30,
                              output_file_bytes=16 << 20, saved_c_bytes=MAX_SAVED_C),
                  rows=[])

    def record():
        report["summary"] = summary(report["rows"])
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")

    def check():
        if sha256(cli.read_bytes()) != report["nirvana_sha256"] or sha256(binary.read_bytes()) != expected:
            report["invalidated"] = "generator or ELF changed during evaluation"
            record()
            raise ValueError(report["invalidated"])

    def emit(mode, stem, *options):
        check()
        result = command([cli, binary, "--symbol", symbol, "--emit", mode, *options], stem, SECONDS)
        check()
        return result

    with TemporaryDirectory(dir=output) as temporary:
        tmp = Path(temporary)
        saved = 0

        def retain(row, stem, name, **view):
            nonlocal saved
            if row["generate"]["status"] != "passed":
                return
            source = (tmp / f"{stem}.stdout").read_bytes()
            saved += len(source)
            if saved > MAX_SAVED_C:
                report["invalidated"] = "generated C storage limit exceeded"
                record()
                raise ValueError(report["invalidated"])
            src = output / f"{name}.c"
            src.write_bytes(source)
            row["sha256"] = sha256(source)
            try:
                row.update(measure(source, **view))
            except ValueError as error:
                row["measurement_error"] = str(error)
            for opt in ("O0", "O2"):
                row[opt] = command(["gcc", "-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror",
                                    "-pedantic", "-" + opt, "-c", src, "-o", tmp / "region.o"],
                                   tmp / opt, SECONDS)
            check()

        report["table_result"] = emit("module-jumps", tmp / "jumps")
        record()
        if report["table_result"]["status"] != "passed":
            raise ValueError("could not enumerate table slots")
        data = (tmp / "jumps.stdout").read_bytes()
        (output / "jumps.json").write_bytes(data)
        table = table_from(data)
        report["full"] = emit("module-region-c", tmp / "full")
        report["rows"] = [dict(slot=i, entry=e["target"]) for i, e in enumerate(table["entries"])]
        record()
        if check_entry:
            entry = report["entry"] = {"pc": dict(generate=report["full"])}
            retain(entry["pc"], "full", "entry")
            record()
            entry["result"] = dict(generate=emit("module-result-c", tmp / "result"))
            retain(entry["result"], "result", "result", result=True)
            record()
        for row in report["rows"]:
            i = row["slot"]
            row["generate"] = emit("module-region-c", tmp / "region", "--region-slot", str(i))
            retain(row, "region", f"s{i}", entry=row["entry"], branch=table["branch"])
            record()
            print(i, hex(row["entry"]), row["generate"]["status"], row.get("lines"), row.get("goto"),
                  *(row.get(o, {}).get("status") for o in ("O0", "O2")), flush=True)
    print(json.dumps(report["summary"], sort_keys=True))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--nirvana", type=Path, default=ROOT / "target/debug/nirvana")
    parser.add_argument("--project", default="bzip2")
    parser.add_argument("--symbol", default="BZ2_decompress")
    parser.add_argument("--check-entry", action="store_true",
                        help="also retain, measure and require compilation of both entry views")
    args = parser.parse_args()
    projects = {p["id"]: p for p in json.loads(MANIFEST.read_text())["projects"]}
    project = projects.get(args.project)
    if not project or args.symbol not in project["entries"]:
        parser.error("expected a project and entry from large-module-entries-v2.json")
    binary = args.inputs.resolve() / project["id"] / project["binary"]
    report = audit(binary, args.symbol, project["sha256"], args.nirvana.resolve(), args.out.resolve(),
                   check_entry=args.check_entry)
    stats = report["summary"]
    if (stats["measured"] != stats["slots"]
            or any(s != {"passed": stats["slots"]} for s in stats["stages"].values())
            or any("lines" not in row or any(row[o]["status"] != "passed" for o in ("O0", "O2"))
                   for row in report.get("entry", {}).values())):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
