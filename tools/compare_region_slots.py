#!/usr/bin/env python3
"""Recount two complete --check-entry archives at identical boundaries.

Only reads files. Compilation results are checked against the saved reports.
Equality of static observations does not establish execution equivalence.
"""
import argparse
import json
from pathlib import Path
import re

from audit_region_slots import MAX_SAVED_C, measure, sha256, table_from


def digest(records):
    return sha256(json.dumps(records, sort_keys=True, separators=(",", ":")).encode())


def generation(root, filename, result, arguments):
    data = (root / filename).read_bytes()
    if (result["status"] != "passed" or result["exit_code"] != 0
            or result["command"][2:] != arguments
            or len(data) != result["stdout_bytes"] or sha256(data) != result["stdout_sha256"]):
        raise ValueError(f"{filename}: generation record or file mismatch")
    return data


def read_archive(root):
    report = json.loads((root / "report.json").read_text())
    if report["schema"] != "nirvana-region-slots-v1" or "invalidated" in report:
        raise ValueError("expected a valid region slots report")
    version = report["nirvana_version"]
    if not re.search(r" git=(?:[0-9a-f]{40}|[0-9a-f]{64}) source_dirty=false$", version):
        raise ValueError("expected a clean, identified build")
    options = ["--symbol", report["symbol"], "--emit"]
    jumps = generation(root, "jumps.json", report["table_result"], options + ["module-jumps"])
    table = table_from(jumps)
    if len(table["entries"]) != len(report["rows"]):
        raise ValueError("incomplete slot list")
    saved = 0

    def recount(row, filename, mode="module-region-c", *, slot=None):
        nonlocal saved
        args = options + [mode]
        if slot is not None:
            args += ["--region-slot", str(slot)]
        data = generation(root, filename, row["generate"], args)
        saved += len(data)
        if saved > MAX_SAVED_C or saved > report["limits"]["saved_c_bytes"]:
            raise ValueError("archive exceeds C storage bound")
        if sha256(data) != row["sha256"] or "measurement_error" in row:
            raise ValueError(f"{filename}: invalid source record")
        for stage in ("O0", "O2"):
            build = row[stage]
            command = build["command"]
            flags = ["gcc", "-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror",
                     "-pedantic", f"-{stage}", "-c"]
            if (build["status"] != "passed" or build["exit_code"] != 0
                    or len(command) != len(flags) + 3 or command[:-3] != flags
                    or Path(command[-3]).name != filename or command[-2] != "-o"):
                raise ValueError(f"{filename}: missing strict {stage} compile")
        metrics = measure(data, row["entry"] if slot is not None else None,
                          table["branch"], result=mode == "module-result-c")
        for key, value in metrics.items():
            if key == "expanded_conditional" and key not in row and "ensure" not in metrics:
                continue  # Predates loop outlining.
            if row.get(key) != value:
                raise ValueError(f"{filename}: inconsistent {key}")
        contract = {k: metrics.pop(k) for k in ("parameters", "boundaries", "reads", "writes")}
        return contract, dict(sha256=row["sha256"], **metrics)

    contract = {k: report[k] for k in ("elf_sha256", "symbol", "compiler", "limits")}
    contract["jumps_sha256"] = sha256(jumps)
    build = {k: report[k] for k in ("nirvana_version", "nirvana_sha256", "collector_sha256")}
    for name, file, mode in [("pc", "entry.c", "module-region-c"),
                             ("result", "result.c", "module-result-c")]:
        contract[name], build[name] = recount(report["entry"][name], file, mode)
    slots, rows = [], []
    for i, row in enumerate(report["rows"]):
        if row["slot"] != i or row["entry"] != table["entries"][i]["target"]:
            raise ValueError(f"slot {i}: wrong index or start PC")
        observed, metrics = recount(row, f"s{i}.c", slot=i)
        slots.append(dict(slot=i, pc=row["entry"], **observed))
        rows.append(metrics)
    contract["slots"] = dict(count=len(slots), contracts_sha256=digest(slots),
                             listed_exits=sum(len(s["boundaries"]) for s in slots),
                             reads=sum(s["reads"] for s in slots), writes=sum(s["writes"] for s in slots))
    totals = {k: sum(r[k] for r in rows)
              for k in ("lines", "bytes", "goto", "forever", "conditional", "continues", "anonymous")}
    build["slots"] = dict(sources_sha256=digest([r["sha256"] for r in rows]),
                          max_line=max(r["max_line"] for r in rows), **totals)
    return contract, build


def compare(before, after):
    contract, old = read_archive(before)
    other, new = read_archive(after)
    for key, value in contract.items():
        if other[key] != value:
            raise ValueError(f"incompatible {key}")
    return dict(schema="nirvana-region-comparison-v1", contract=contract, before=old, after=new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    try:
        result = compare(args.before, args.after)
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
