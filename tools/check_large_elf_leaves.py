#!/usr/bin/env python3
"""Compare four declared leaf profiles with exact bytes from the audited ELF.

The oracle executes position-independent, stack-free leaf bytes. Observations
are the return (where specified) and every byte of the caller's 256-byte RAM.
This profile covers ordinary execution, with valid buffers and no imports.
"""
import argparse
import ctypes
import hashlib
import json
import mmap
from pathlib import Path
import random
import re
import subprocess
import sys

from audit_ctf import code_bytes, elf_loads
from audit_large_elf import command, sha256

ABI = [7, 6, 2, 1, 8, 9]
PROFILES = {"sqlite3GetVarint": ("sqlite", "varint", True),
            "walChecksumBytes": ("sqlite", "checksum", False),
            "luaO_utf8esc": ("lua", "utf8", True),
            "luaV_shiftl": ("lua", "shift", True)}


def wrapper(source, corrupt=False):
    registers = {name: int(reg) for name, reg in re.findall(
        r"/\* (\w+): input machine register (\d+) \*/", source)}
    signature = re.search(r"uint64_t nirvana_readable\(([^)]*)\)", source)
    if not signature:
        raise ValueError("missing readable function signature")
    arguments = []
    for parameter in signature[1].split(","):
        name = parameter.strip().split()[-1].lstrip("*")
        if name == "void":
            continue
        if name in {"memory", "base", "size"}:
            arguments.append(name)
        elif registers.get(name) in ABI:
            arguments.append(f"a[{ABI.index(registers[name])}]")
        else:
            raise ValueError(f"leaf profile requires extra register: {name}")
    call = "nirvana_readable(" + ", ".join(arguments) + ")"
    if corrupt is True or corrupt == "return":
        call = "(" + call + " ^ UINT64_C(1))"
    damage = "memory[0] ^= UINT8_C(1);\n" if corrupt == "memory" else ""
    return source + "\nuint64_t nv_case(" + ", ".join(f"uint64_t a{i}" for i in range(6)) + ", uint8_t *memory, uint64_t base, uint64_t size) {\n" + \
        "uint64_t a[6] = {a0,a1,a2,a3,a4,a5}; (void)a; (void)memory; (void)base; (void)size;\n" + damage + "return " + call + ";\n}\n"


def vectors(profile, count):
    rng = random.Random(0x4E495256)
    for index in range(count):
        initial = bytearray(rng.randbytes(256))
        if profile == "varint":
            # Exercise all nine encodings before the random byte strings.
            length = index % 9 + 1
            initial[16:25] = bytes([0x80] * (length - 1) + [index & 0x7f] + [0] * (9 - length)) if index < 90 else rng.randbytes(9)
            args = [("ptr", 16), ("ptr", [16, 24, 64][index % 3])]
        elif profile == "checksum":
            args = [index % 2, ("ptr", 16), 8 * (index % 8 + 1),
                    0 if index % 3 == 0 else ("ptr", 128), ("ptr", 128 if index % 2 else 160)]
        elif profile == "utf8":
            boundaries = [0, 1, 0x7f, 0x80, 0x7ff, 0x800, 0xffff, 0x10000, 0x10ffff, 0x7fffffff]
            args = [("ptr", 16), boundaries[index] if index < len(boundaries) else rng.getrandbits(31)]
        elif profile == "shift":
            boundaries = [0, 1, 63, 64, 65, -1, -63, -64, -65, -(1 << 63), (1 << 63) - 1]
            args = [rng.getrandbits(64), boundaries[index] if index < len(boundaries) else rng.getrandbits(64)]
        else:
            raise ValueError(profile)
        yield bytes(initial), args


def worker(configuration):
    spec = json.loads(configuration.read_text())
    code = bytes.fromhex(spec["code_hex"])
    executable = mmap.mmap(-1, len(code), prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
    executable.write(code)
    address = ctypes.addressof(ctypes.c_char.from_buffer(executable))
    native = ctypes.CFUNCTYPE(ctypes.c_uint64, *([ctypes.c_uint64] * 6))(address)
    libraries = [ctypes.CDLL(path) for path in spec["libraries"]]
    functions = []
    for library in libraries:
        function = library.nv_case
        function.argtypes = [ctypes.c_uint64] * 6 + [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
        function.restype = ctypes.c_uint64
        functions.append(function)
    observed = hashlib.sha256()
    inputs = hashlib.sha256()
    cases, comparisons, mismatches = 0, 0, []
    for initial, symbolic in vectors(spec["profile"], spec["count"]):
        inputs.update(initial + json.dumps(symbolic, separators=(",", ":")).encode())
        memory = (ctypes.c_uint8 * len(initial)).from_buffer_copy(initial)
        base = ctypes.addressof(memory)
        arguments = [(base + value[1]) if isinstance(value, tuple) else value & ((1 << 64) - 1) for value in symbolic]
        arguments += [0] * (6 - len(arguments))
        expected_return = native(*arguments)
        expected_memory = bytes(memory)
        observed.update((expected_return if spec["observe_return"] else 0).to_bytes(8, "little") + expected_memory)
        for index, function in enumerate(functions):
            generated = (ctypes.c_uint8 * len(initial)).from_buffer_copy(initial)
            value = function(*arguments, generated, base, len(initial))
            comparisons += 1
            if ((spec["observe_return"] and value != expected_return) or bytes(generated) != expected_memory):
                if len(mismatches) < 8:
                    mismatches.append(dict(case=cases, library=index, return_expected=expected_return,
                                           return_actual=value, memory_equal=bytes(generated) == expected_memory))
        cases += 1
    result = dict(cases=cases, comparisons=comparisons, input_sha256=inputs.hexdigest(),
                  native_observations_sha256=observed.hexdigest(), mismatches=mismatches,
                  status="passed" if not mismatches else "mismatch")
    executable.close()
    print(json.dumps(result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--checkpoint", type=Path, help="retain the JSON evidence after managed output cleanup")
    parser.add_argument("--count", type=int, default=2048)
    parser.add_argument("--worker", type=Path)
    options = parser.parse_args()
    if options.worker:
        worker(options.worker)
        return
    if not options.audit or not options.inputs or not options.output or options.count < 11:
        parser.error("--audit, --inputs, --output and count >= 11 required")
    report = json.loads(options.audit.read_text())
    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    result = dict(schema="nirvana-large-elf-leaves-v1", audit_sha256=sha256(options.audit.read_bytes()),
                  evaluator_sha256=sha256(Path(__file__).read_bytes()),
                  contract="exact ELF leaf bytes; ordinary return and all 256 caller RAM bytes; no faults/imports/stack",
                  cases=[])
    for symbol, (project, profile, observe_return) in PROFILES.items():
        binary_name = "sqlite3" if project == "sqlite" else "lua"
        binary = options.inputs.resolve() / project / binary_name
        data = binary.read_bytes()
        case_index, case = next((i, c) for i, c in enumerate(report["cases"]) if c["binary_name"] == binary_name)
        if sha256(data) != case["binary_sha256"]:
            raise ValueError("audited binary identity mismatch")
        number, row = next((i, r) for i, r in enumerate(case["functions"]) if r["symbol"] == symbol)
        source_path = options.audit.parent / f"{case_index}-{binary_name}" / f"fn-{number:04d}" / "readable.c"
        source = source_path.read_text()
        if sha256(source.encode()) != row["readable_c"]["stdout_sha256"]:
            raise ValueError("audited C identity mismatch")
        assembly = subprocess.check_output(["objdump", "-d", "-M", "intel", "--disassemble=" + symbol, binary], text=True, timeout=15)
        if re.search(r"\b(rip|rsp|push|pop|call)\b", assembly):
            raise ValueError("leaf execution requires no PC-relative operands, stack or calls")
        directory = output / symbol
        directory.mkdir()
        (directory / "original.asm").write_text(assembly)
        code = code_bytes(data, elf_loads(data), row["address"], row["size"])
        (directory / "original.bin").write_bytes(code)
        libraries = []
        compiles = []
        for optimization in ["O0", "O2"]:
            wrapped = directory / (optimization + ".c")
            wrapped.write_text(wrapper(source))
            library = directory / (optimization + ".so")
            compiled = command(["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-" + optimization,
                                "-shared", "-fPIC", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                                wrapped, "-o", library], directory / (optimization + "-build"), 30)
            compiles.append(compiled)
            if compiled["status"] != "passed":
                raise ValueError(compiled)
            libraries.append(str(library))
        spec = dict(code_hex=code.hex(), profile=profile, count=options.count,
                    observe_return=observe_return, libraries=libraries)
        configuration = directory / "worker.json"
        configuration.write_text(json.dumps(spec))
        run = command([sys.executable, Path(__file__).resolve(), "--worker", configuration], directory / "run", 30)
        row_result = dict(symbol=symbol, binary_sha256=case["binary_sha256"], address=row["address"],
                          size=row["size"], code_sha256=sha256(code), c_sha256=row["readable_c"]["stdout_sha256"],
                          observe_return=observe_return, compiles=compiles, run=run)
        if run["status"] == "passed":
            row_result["observations"] = json.loads((directory / "run.stdout").read_text())
        if profile == "shift":
            row_result["negative_controls"] = []
            for mutation in ["return", "memory"]:
                label = "negative-" + mutation
                corrupt = directory / (label + ".c")
                corrupt.write_text(wrapper(source, corrupt=mutation))
                library = directory / (label + ".so")
                compiled = command(["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2",
                                    "-shared", "-fPIC", corrupt, "-o", library], directory / (label + "-build"), 30)
                if compiled["status"] != "passed":
                    raise ValueError(compiled)
                spec.update(count=11, libraries=[str(library)])
                configuration.write_text(json.dumps(spec))
                negative = command([sys.executable, Path(__file__).resolve(), "--worker", configuration],
                                   directory / (label + "-run"), 30)
                control = dict(mutation=mutation, compilation=compiled, run=negative)
                if negative["status"] == "passed":
                    control["observations"] = json.loads((directory / (label + "-run.stdout")).read_text())
                row_result["negative_controls"].append(control)
        result["cases"].append(row_result)
        (output / "report.json").write_text(json.dumps(result, indent=2) + "\n")
        print(symbol, row_result.get("observations", run), flush=True)
    positive = all(case.get("observations", {}).get("status") == "passed" for case in result["cases"])
    controls = result["cases"][-1].get("negative_controls", [])
    negative = len(controls) == 2 and all(control.get("observations", {}).get("status") == "mismatch" for control in controls)
    result["status"] = "passed" if positive and negative else "failed"
    (output / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    if options.checkpoint:
        options.checkpoint.parent.mkdir(parents=True, exist_ok=True)
        options.checkpoint.write_text(json.dumps(result, indent=2) + "\n")
    if result["status"] != "passed":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
