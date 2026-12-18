#!/usr/bin/env python3
"""Recount matched module-entry probes, retaining failures and timeouts.

This is a static comparison. Even equal resume sets or region frontiers do
not substitute for an execution oracle or a reader study.
"""
import argparse
import json
from pathlib import Path
import re

from audit_large_elf import sha256
from audit_region_slots import measure
from profile_module_c import profile

LIMITS = dict(stage_seconds=30, address_space_bytes=1 << 30, output_file_bytes=16 << 20)
MODES = {"module-ir": None, "module-locals-c": "compiles", "module-result-c": "result_compiles"}
FLAGS = ["gcc", "-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"]


def ir_tokens(root, stem, digest):
    """Preserve headers byte-for-byte and compare ordered Rust Debug tokens.

    The instruction types have no string fields. Refuse to normalize other
    formats or to join two words/numbers separated by whitespace.
    """
    data = (root / (stem + "-module-ir.stdout")).read_bytes()
    if sha256(data) != digest:
        raise ValueError(f"{stem}: IR changed during comparison")
    header = re.match(rb"(?:(?:function|import) [^\n]*\n)*", data)[0]
    body = data[len(header):]
    if not body or re.search(rb"[^\w \r\n\t:(){}\[\],]|\w\s+\w", body):
        return None
    compact = body.translate(None, b" \t\r\n")
    return header, re.sub(rb",(?=[)\]}])", b"", compact)


def recount(data, symbol, mode):
    if mode == "module-result-c":
        return measure(data, result=True)
    report = profile(data)
    functions = [f for f in report["functions"] if f["name"] == symbol]
    if len(functions) != 1:
        raise ValueError("expected one body for the entry symbol")
    f = functions[0]
    metrics = {k: f[k] for k in ("pc", "lines", "steps", "resume_pcs_sha256", "duplicate_steps",
                                 "register_only_steps", "body_reloads", "body_step_gotos", "body_resume_gotos",
                                 "body_budget_returns", "direct_comparisons", "locals_fallback", "goto_fallback")}
    for k in ("partial_loop_heads", "partial_ifs", "placed_cases"):
        metrics[k] = len(f[k])
    # Also check the complete closure. The same entry can be emitted with
    # a changed set of guest functions or interior PCs in one of its callees.
    closure = sorted((int(fn["pc"], 16), fn["resume_pcs_sha256"]) for fn in report["functions"])
    metrics["module_functions"] = len(closure)
    metrics["module_locals_fallback"] = sum(fn["locals_fallback"] is not None for fn in report["functions"])
    for key in ("resume_cases", "resume_lines", "resume_reloads", "resume_defaults", "repeated_resume_reloads"):
        metrics[key] = f[key]
        metrics["module_" + key] = report["totals"][key]
    metrics["module_resume_sha256"] = sha256(
        "".join(f"{pc} {digest}\n" for pc, digest in closure).encode("ascii"))
    return metrics


def stage(root, stem, result):
    status, code = result["status"], result["exit_code"]
    if not ((status == "passed" and code == 0)
            or (status == "failed" and isinstance(code, int) and code != 0)
            or (status in ("timeout", "evaluator_error") and code is None)):
        raise ValueError(f"{stem}: inconsistent exit status")
    path = root / (stem + ".stdout")
    if path.stat().st_size > LIMITS["output_file_bytes"]:
        raise ValueError(f"{stem}: over output limit")
    data = path.read_bytes()
    if len(data) != result["stdout_bytes"] or sha256(data) != result["stdout_sha256"]:
        raise ValueError(f"{stem}: archived output mismatch")
    stderr = (root / (stem + ".stderr")).read_text(errors="replace")[:4096]
    if stderr != result["stderr"]:
        raise ValueError(f"{stem}: archived diagnostic mismatch")
    row = dict(status=status, seconds=result["seconds"])
    if status != "passed":
        row["reason"] = result["failure_kind"]
        if stderr.strip():
            # Keep the specific first diagnostic, omitting temporary working paths.
            row["diagnostic"] = re.sub(r"/[^\s:]+/", "", stderr.strip().splitlines()[-1])[:250]
    return row, data


def read_case(root, case, project, symbol):
    if (case["symbol"], case["binary"], case["binary_sha256"]) != (
            symbol, project["binary"], project["sha256"]) or set(case["outputs"]) != set(MODES):
        raise ValueError(f"{symbol}: entry, binary or output set mismatch")
    prefix = project["id"] + "-" + symbol + "-"
    if not re.fullmatch(r"[a-zA-Z0-9_-]+", prefix):
        raise ValueError("expected a simple archive stem")
    result = {}
    for mode, compile_key in MODES.items():
        record = case["outputs"][mode]
        args = record["command"]
        if (Path(args[1]).name != project["binary"]
                or args[2:] != ["--symbol", symbol, "--emit", mode]):
            raise ValueError(f"{symbol}: inconsistent generator arguments")
        stem = prefix + mode
        row, data = stage(root, stem, record)
        result[mode] = row
        ok = row["status"] == "passed"
        if ok:
            row.update(sha256=sha256(data), output_bytes=len(data))
        if not compile_key:
            continue
        if not ok:
            if compile_key in case:
                raise ValueError(f"{symbol}: compile after failed generation")
            for opt in ("O0", "O2"):
                row[opt] = dict(status="not_attempted")
            continue
        try:
            row["entry"] = recount(data, symbol, mode)
        except (IndexError, ValueError) as exc:
            row["measurement_error"] = str(exc)
        builds = case[compile_key]
        if [b["optimization"] for b in builds] != ["O0", "O2"]:
            raise ValueError(f"{symbol}: incomplete compile pair")
        for build in builds:
            args, opt = build["command"], build["optimization"]
            if (args[:-3] != FLAGS + ["-" + opt, "-c"] or args[-2] != "-o"
                    or Path(args[-3]).name != stem + ".stdout"):
                raise ValueError(f"{symbol}: inconsistent compiler arguments")
            log = prefix + ("result-" if mode == "module-result-c" else "") + opt
            row[opt], _ = stage(root, log, build)
    return result


def read_archive(root, manifest):
    report = json.loads((root / "report.json").read_text())
    if (report["schema"] != "nirvana-large-module-probe-v2" or "invalidated" in report
            or report["manifest_sha256"] != sha256(manifest.read_bytes())
            or report["limits"] != LIMITS):
        raise ValueError("expected a valid fixed-input probe with both C modes")
    if not re.search(r" git=(?:[0-9a-f]{40}|[0-9a-f]{64}) source_dirty=false$", report["nirvana_version"]):
        raise ValueError("expected a clean generator with a known revision")
    contract = {k: report[k] for k in ("manifest_sha256", "collector_sha256", "compiler", "limits")}
    identity = {k: report[k] for k in ("nirvana_version", "nirvana_sha256")}
    cases = report["cases"]
    rows = {}
    stems = set()
    for p in json.loads(manifest.read_text())["projects"]:
        if len(p["entries"]) != len(p["symbol_bytes"]):
            raise ValueError("missing entry sizes")
        for symbol, size in zip(p["entries"], p["symbol_bytes"]):
            key = p["id"], symbol, size, p["sha256"]
            stem = p["id"] + "-" + symbol
            if size <= 0 or stem in stems or len(rows) >= len(cases):
                raise ValueError("invalid entry list")
            stems.add(stem)
            rows[key] = read_case(root, cases[len(rows)], p, symbol)
    if not rows or len(rows) != len(cases):
        raise ValueError("incomplete or extra cases")
    return contract, identity, rows


def summary(rows):
    counts = dict(total=len(rows))
    for mode, compiles in MODES.items():
        counts[mode] = {}
        for step in (["generate", "measured", "O0", "O2", "compiled_pair"] if compiles else ["generate"]):
            def passed(which):
                if step == "measured":
                    return {i for i, r in enumerate(rows) if "entry" in r[which][mode]}
                if step == "compiled_pair":
                    return {i for i, r in enumerate(rows)
                            if all(r[which][mode][opt]["status"] == "passed" for opt in ("O0", "O2"))}
                return {i for i, r in enumerate(rows)
                        if (r[which][mode] if step == "generate" else r[which][mode][step])["status"] == "passed"}
            old, new = passed("before"), passed("after")
            counts[mode][step] = dict(before=len(old), after=len(new), both=len(old & new))
    return counts


def compare(before, after, manifest):
    contract, old, left = read_archive(before, manifest)
    other, new, right = read_archive(after, manifest)
    if contract != other or left.keys() != right.keys():
        raise ValueError("incompatible archives")
    rows = []
    for key, first in left.items():
        project, symbol, size, elf = key
        bucket = "small" if size < 1024 else "medium" if size < 4096 else "large"
        second = right[key]
        common = {}
        for mode, fields in (("module-ir", ("sha256",)),
                             ("module-locals-c", ("pc", "resume_cases", "resume_pcs_sha256", "module_resume_sha256")),
                             ("module-result-c", ("parameters", "boundaries"))):
            a, b = first[mode], second[mode]
            if mode != "module-ir":
                a, b = a.get("entry", {}), b.get("entry", {})
            if all(k in a and k in b for k in fields):
                common[mode] = {k: a[k] == b[k] for k in fields}
                if mode == "module-ir" and not common[mode]["sha256"]:
                    stem = project + "-" + symbol
                    lhs = ir_tokens(before, stem, a["sha256"])
                    rhs = ir_tokens(after, stem, b["sha256"])
                    if lhs is not None and rhs is not None:
                        common[mode]["debug_tokens"] = lhs == rhs
        rows.append(dict(project=project, symbol=symbol, symbol_bytes=size, binary_sha256=elf,
                         stratum=bucket, equal=common, before=first, after=second))
    strata = {k: summary([r for r in rows if r["stratum"] == k]) for k in ("small", "medium", "large")}
    projects = {k: summary([r for r in rows if r["project"] == k]) for k in sorted({r["project"] for r in rows})}
    return dict(schema="nirvana-module-recovery-comparison-v1", contract=contract,
                before=old, after=new, summary=summary(rows), projects=projects, strata=strata, cases=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--manifest", type=Path, required=True)
    args = parser.parse_args()
    try:
        print(json.dumps(compare(args.before, args.after, args.manifest), indent=2))
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
