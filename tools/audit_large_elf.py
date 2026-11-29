#!/usr/bin/env python3
"""Measure whole-module and sized-function recovery from existing x86-64 ELFs.

This is a development audit: generation and compilation are separate gates;
execution equivalence requires an additional, explicit oracle.
"""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import time

from audit_ctf import code_bytes, elf_loads
from process_job import Job

ROOT = Path(__file__).resolve().parent.parent


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def function_catalog(text):
    """Keep every defined, positive-size FUNC; aliases share one code region."""
    regions = {}
    for line in text.splitlines():
        fields = line.split()
        if (len(fields) < 8 or fields[3] != "FUNC" or fields[6] in {"UND", "ABS"}
                or int(fields[2]) <= 0):
            continue
        key = int(fields[1], 16), int(fields[2])
        regions.setdefault(key, set()).add(fields[7])
    return [dict(address=address, size=size, names=sorted(names), symbol=sorted(names)[0])
            for (address, size), names in sorted(regions.items())]


def failure_kind(result):
    if result["status"] != "failed":
        return result["status"]
    error = result["stderr"].lower()
    if any(word in error for word in ["limit", "exceeds", "too large", "allocation failed"]):
        return "resource_limit"
    if "unsupported opcode e8" in error:
        return "direct_call_boundary"
    if "indirect call/jump" in error:
        return "indirect_control_boundary"
    if "tail jump to import" in error:
        return "external_tail_call"
    if any(word in error for word in ["relocation", "plt", "import", "linked image"]):
        return "link_or_runtime"
    if any(word in error for word in ["call", "external effect"]):
        return "call_boundary"
    if "control flow leaves" in error:
        return "out_of_function_control"
    if any(word in error for word in ["opcode", "instruction", "decode", "prefix"]):
        return "instruction_or_lifting"
    if any(word in error for word in ["structure", "cfg", "reduc"]):
        return "control_structure"
    return "other"


def command(argv, stem, seconds):
    """Bound memory/output and drain descendants on timeout before returning."""
    stem.parent.mkdir(parents=True, exist_ok=True)
    stdout, stderr = stem.with_suffix(".stdout"), stem.with_suffix(".stderr")
    started = time.monotonic()
    status, code = "passed", None
    limited = ["prlimit", "--as=1073741824", "--fsize=16777216", "--core=0", "--", *map(str, argv)]
    try:
        with stdout.open("wb") as out, stderr.open("wb") as err:
            with Job(limited, stdout=out, stderr=err) as job:
                try:
                    code = job.wait(timeout=max(0.001, seconds))
                    status = "passed" if code == 0 else "failed"
                except subprocess.TimeoutExpired:
                    status = "timeout"
                    job.cancel()
                    job.wait()
    except OSError as error:
        status = "evaluator_error"
        stderr.write_text(str(error))
    data = stdout.read_bytes() if stdout.exists() else b""
    result = dict(command=list(map(str, argv)), status=status, exit_code=code,
                  seconds=round(time.monotonic() - started, 6),
                  stdout_bytes=len(data), stdout_sha256=sha256(data),
                  stderr=stderr.read_text(errors="replace")[:4096])
    if status != "passed":
        result["failure_kind"] = failure_kind(result)
    return result


def summarize(rows):
    counts = collections.Counter(dict.fromkeys(
        ["attempted", "not_attempted", "ir_passed", "readable_c_passed",
         "compile_O0_passed", "compile_O2_passed"], 0))
    counts["total"] = len(rows)
    failures = collections.Counter()
    for row in rows:
        if "ir" not in row:
            counts["not_attempted"] += 1
            continue
        counts["attempted"] += 1
        for stage in ["ir", "readable_c", "compile_O0", "compile_O2"]:
            if stage not in row:
                break
            if row[stage]["status"] == "passed":
                counts[stage + "_passed"] += 1
            else:
                failures[stage + ":" + failure_kind(row[stage])] += 1
                break
    return dict(counts), dict(failures)


def diagnose_first_failures(binary, case):
    """Attach objdump context to the first rejected instruction, checking bytes."""
    data = binary.read_bytes()
    loads = elf_loads(data)
    bias = 0x10000 if int.from_bytes(data[16:18], "little") == 3 else 0
    case["load_bias"] = bias
    text = subprocess.check_output(["objdump", "-d", "-M", "intel", "--insn-width=16", binary],
                                   text=True, timeout=30)
    instructions = {}
    for line in text.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)\s*(.*)", line)
        if match:
            instructions[int(match[1], 16)] = (bytes.fromhex(match[2]), match[3].strip())
    mnemonics = collections.Counter()
    tls_guards = 0
    for row in case["functions"]:
        error = row.get("ir", {}).get("stderr", "")
        match = re.search(r"decode at (0x[0-9a-f]+)", error)
        if not match:
            continue
        address = int(match[1], 16) - bias
        if not row["address"] <= address < row["address"] + row["size"] or address not in instructions:
            continue
        code, assembly = instructions[address]
        if code_bytes(data, loads, address, len(code)) != code:
            raise ValueError("diagnostic instruction bytes differ from audited ELF")
        row["failure_instruction"] = dict(address=address, hex=code.hex(), assembly=assembly)
        mnemonics[assembly.split()[0]] += 1
        tls_guards += int("fs:0x28" in assembly)
    case["first_failure_mnemonics"] = dict(mnemonics)
    case["first_failure_tls_guard_reads"] = tls_guards


def checkpoint(report, output):
    """Retain all function outcomes in a compact, replayable text table."""
    fields = ["binary", "symbol", "address", "size", "ir", "readable_c", "compile_O0", "compile_O2",
              "failure_stage", "failure_kind", "failure_detail", "failure_address", "failure_assembly",
              "failure_code_hex", "c_bytes", "c_sha256", "ir_sha256", "seconds"]
    table = output / "observations.tsv"
    cases = []
    with table.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for case in report["cases"]:
            summary = {k: v for k, v in case.items() if k not in {"functions", "counts", "failures"}}
            summary["counts"], summary["failures"] = summarize(case["functions"])
            summary["recovered_function_bytes"] = sum(row["size"] for row in case["functions"]
                                                      if row.get("readable_c", {}).get("status") == "passed")
            cases.append(summary)
            for row in case["functions"]:
                record = dict(binary=case["binary_name"], symbol=row["symbol"],
                              address=hex(row["address"]), size=row["size"])
                for stage in ["ir", "readable_c", "compile_O0", "compile_O2"]:
                    result = row.get(stage, {})
                    record[stage] = result.get("status", "not_attempted")
                    if result and result["status"] != "passed" and "failure_stage" not in record:
                        record.update(failure_stage=stage, failure_kind=failure_kind(result),
                                      failure_detail=result.get("stderr", "").strip())
                c = row.get("readable_c", {})
                instruction = row.get("failure_instruction", {})
                record.update(c_bytes=c.get("stdout_bytes", ""), c_sha256=c.get("stdout_sha256", ""),
                              failure_address=instruction.get("address", ""),
                              failure_assembly=instruction.get("assembly", ""), failure_code_hex=instruction.get("hex", ""),
                              ir_sha256=row.get("ir", {}).get("stdout_sha256", ""),
                              seconds=round(sum(row.get(stage, {}).get("seconds", 0)
                                                for stage in ["ir", "readable_c", "compile_O0", "compile_O2"]), 6))
                writer.writerow(record)
    result = {k: v for k, v in report.items() if k != "cases"}
    result.update(cases=cases, observations_sha256=sha256(table.read_bytes()),
                  observations_file=table.name, reporter_sha256=sha256(Path(__file__).read_bytes()))
    (output / "checkpoint.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def verify_checkpoint(path):
    """Recompute the stage denominators from the retained text observations."""
    saved = json.loads(path.read_text())
    table = path.parent / saved["observations_file"]
    if sha256(table.read_bytes()) != saved["observations_sha256"]:
        raise ValueError("observation table SHA-256 mismatch")
    rows = collections.defaultdict(list)
    with table.open(newline="") as stream:
        for record in csv.DictReader(stream, delimiter="\t"):
            row = dict(size=int(record["size"]))
            for stage in ["ir", "readable_c", "compile_O0", "compile_O2"]:
                if record[stage] != "not_attempted":
                    row[stage] = dict(status=record[stage], stderr=record["failure_detail"]
                                      if record["failure_stage"] == stage else "")
            rows[record["binary"]].append(row)
    if set(rows) != {case["binary_name"] for case in saved["cases"]}:
        raise ValueError("observation case set differs")
    for case in saved["cases"]:
        counts, failures = summarize(rows[case["binary_name"]])
        if counts != case["counts"] or failures != case["failures"]:
            raise ValueError("observation stage counts differ")
        recovered = sum(row["size"] for row in rows[case["binary_name"]]
                        if row.get("readable_c", {}).get("status") == "passed")
        if recovered != case["recovered_function_bytes"]:
            raise ValueError("observation byte coverage differs")
        if sum(row["size"] for row in rows[case["binary_name"]]) != case["function_bytes"]:
            raise ValueError("observation function byte denominator differs")
    return saved


def audit_function(nirvana, binary, row, directory, deadline, seconds):
    result = dict(row)
    if time.monotonic() >= deadline:
        return result
    directory.mkdir(parents=True, exist_ok=True)
    for stage, mode in [("ir", "ir"), ("readable_c", "readable-c")]:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            result[stage] = dict(status="budget_exhausted", stderr="shared audit deadline")
            return result
        stem = directory / stage
        result[stage] = command([nirvana, binary, "--symbol", row["symbol"], "--emit", mode],
                                stem, min(seconds, remaining))
        output = stem.with_suffix(".stdout")
        if result[stage]["status"] != "passed":
            return result
        if stage == "ir":
            output.unlink()
        else:
            source = directory / "readable.c"
            output.rename(source)
            result[stage]["goto_count"] = len(re.findall(rb"\bgoto\b", source.read_bytes()))
    for optimization in ["O0", "O2"]:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            result["compile_" + optimization] = dict(status="budget_exhausted", stderr="shared audit deadline")
            break
        obj = directory / "compiled.o"
        result["compile_" + optimization] = command(
            ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-" + optimization,
             "-c", directory / "readable.c", "-o", obj], directory / optimization,
            min(8, remaining))
        obj.unlink(missing_ok=True)
        if result["compile_" + optimization]["status"] != "passed":
            break
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="*")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify-checkpoint", type=Path)
    parser.add_argument("--nirvana", type=Path, default=ROOT / "target/debug/nirvana")
    parser.add_argument("--seconds", type=float, default=1800)
    parser.add_argument("--function-seconds", type=float, default=3)
    parser.add_argument("--workers", type=int, default=2)
    options = parser.parse_args()
    if options.verify_checkpoint:
        saved = verify_checkpoint(options.verify_checkpoint)
        print(json.dumps({case["binary_name"]: case["counts"] for case in saved["cases"]}))
        return
    if not options.binaries or not options.output:
        parser.error("input binaries and --output required")
    if len({binary.name for binary in options.binaries}) != len(options.binaries):
        parser.error("input binary basenames must be distinct")
    if options.seconds <= 0 or options.function_seconds <= 0 or not 1 <= options.workers <= 8:
        parser.error("positive time limits and 1..8 workers required")
    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    nirvana = options.nirvana.resolve()
    started = time.monotonic()
    deadline = started + options.seconds
    report = dict(schema="nirvana-large-elf-audit-v1", scope="development; existing sized-function symbols",
                  contract="static generation and strict C compilation; execution equivalence not measured",
                  nirvana_version=subprocess.check_output([nirvana, "--version"], text=True).strip(),
                  nirvana_sha256=sha256(nirvana.read_bytes()), platform=platform.platform(),
                  generator_sha256=sha256(Path(__file__).read_bytes()),
                  compiler=subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
                  limits=dict(seconds=options.seconds, function_seconds=options.function_seconds,
                              workers=options.workers, process_address_bytes=1073741824,
                              process_output_file_bytes=16777216), cases=[])
    for index, path in enumerate(options.binaries):
        binary = path.resolve()
        directory = output / f"{index}-{binary.name}"
        directory.mkdir()
        data = binary.read_bytes()
        if data[:7] != b"\x7fELF\x02\x01\x01" or data[18:20] != b"\x3e\x00":
            raise ValueError(f"requires ELF64 little-endian x86-64: {binary}")
        metadata = subprocess.check_output(["readelf", "--wide", "--syms", binary], text=True, timeout=15)
        (directory / "symbols.txt").write_text(metadata)
        rows = function_catalog(metadata)
        case = dict(binary_name=binary.name, binary_sha256=sha256(data), binary_bytes=len(data),
                    function_bytes=sum(r["size"] for r in rows), functions=rows, module={})
        build = binary.parent / "build.json"
        if build.exists():
            case["input_build"] = json.loads(build.read_text())
        report["cases"].append(case)
        for mode in ["module-ir", "module-locals-c"]:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                case["module"][mode] = dict(status="budget_exhausted", stderr="shared audit deadline")
                continue
            case["module"][mode] = command([nirvana, binary, "--symbol", "main", "--emit", mode],
                                            directory / mode, min(30, remaining))
        tasks = list(enumerate(rows))
        def run(item):
            number, row = item
            return audit_function(nirvana, binary, row, directory / f"fn-{number:04d}",
                                  deadline, options.function_seconds)
        with ThreadPoolExecutor(max_workers=options.workers) as pool:
            for number, result in enumerate(pool.map(run, tasks)):
                case["functions"][number] = result
                if (number + 1) % 50 == 0:
                    case["counts"], case["failures"] = summarize(case["functions"])
                    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
                    print(binary.name, number + 1, case["counts"], flush=True)
        case["counts"], case["failures"] = summarize(case["functions"])
        diagnose_first_failures(binary, case)
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(binary.name, case["counts"], case["failures"], flush=True)
    report["elapsed_seconds"] = round(time.monotonic() - started, 3)
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    checkpoint(report, output)


if __name__ == "__main__":
    main()
