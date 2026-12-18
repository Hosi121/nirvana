#!/usr/bin/env python3
"""Audit pinned entry-rooted modules from large ELF inputs with bounded output."""
import argparse
import json
from pathlib import Path
import subprocess

from audit_large_elf import command, function_catalog, sha256

ROOT = Path(__file__).resolve().parent.parent


def verify_sizes(project, binary):
    if "symbol_bytes" not in project:
        return
    symbols = subprocess.check_output(["readelf", "-Ws", binary], text=True)
    catalog = function_catalog(symbols)
    found = [{f["size"] for f in catalog if name in f["names"]} for name in project["entries"]]
    if found != [{size} for size in project["symbol_bytes"]]:
        raise ValueError(f"entry size mismatch: {binary}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--nirvana", type=Path, default=ROOT / "target/debug/nirvana")
    parser.add_argument("--manifest", type=Path, default=ROOT / "tools/corpora/large-module-entries-v1.json")
    parser.add_argument("--check-result", action="store_true",
                        help="also generate and compile the entry-only C returning a PC and optional RAX")
    options = parser.parse_args()
    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    nirvana = options.nirvana.resolve()
    manifest = json.loads(options.manifest.read_text())
    report = dict(schema="nirvana-large-module-probe-v1", collector_sha256=sha256(Path(__file__).read_bytes()),
                  manifest_sha256=sha256(options.manifest.read_bytes()), nirvana_sha256=sha256(nirvana.read_bytes()),
                  nirvana_version=subprocess.check_output([nirvana, "--version"], text=True).strip(),
                  compiler=subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
                  limits=dict(stage_seconds=30, address_space_bytes=1 << 30, output_file_bytes=16 << 20), cases=[])
    modes = ["module-ir", "module-locals-c"]
    if options.check_result:
        modes.append("module-result-c")
        report["schema"] = "nirvana-large-module-probe-v2"

    def verify_identity():
        # Cargo integration tests may relink the CLI too. Never combine rows
        # from different generators under a single recorded binary identity.
        if sha256(nirvana.read_bytes()) != report["nirvana_sha256"]:
            report["invalidated"] = "Nirvana binary changed during evaluation"
            (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            raise ValueError(report["invalidated"] + "; rerun after build jobs finish")

    verify_identity()
    for project in manifest["projects"]:
        binary = options.inputs.resolve() / project["id"] / project["binary"]
        if sha256(binary.read_bytes()) != project["sha256"]:
            raise ValueError(f"input ELF identity mismatch: {binary}")
        verify_sizes(project, binary)
        for symbol in project["entries"]:
            case = dict(binary=project["binary"], binary_sha256=project["sha256"], symbol=symbol, outputs={})
            for mode in modes:
                verify_identity()
                stem = output / (project["id"] + "-" + symbol + "-" + mode)
                result = command([nirvana, binary, "--symbol", symbol, "--emit", mode], stem, 30)
                verify_identity()
                case["outputs"][mode] = result
                if mode != "module-ir" and result["status"] == "passed":
                    result_c = mode == "module-result-c"
                    compiles = []
                    case["result_compiles" if result_c else "compiles"] = compiles
                    for optimization in ["O0", "O2"]:
                        obj = output / "compiled.o"
                        log = ("result-" if result_c else "") + optimization
                        compiled = command(["gcc", "-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic",
                                            "-" + optimization, "-c", stem.with_suffix(".stdout"), "-o", obj],
                                           output / (project["id"] + "-" + symbol + "-" + log), 30)
                        compiles.append(dict(optimization=optimization, **compiled))
                        obj.unlink(missing_ok=True)
            verify_identity()
            report["cases"].append(case)
            (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            print(project["id"], symbol, {mode: result["status"] for mode, result in case["outputs"].items()}, flush=True)


if __name__ == "__main__":
    main()
