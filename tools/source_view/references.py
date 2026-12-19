"""Join machine PCs, GCC line tables and both unedited Nirvana C views."""

import csv
import hashlib
import re
import subprocess
from collections import defaultdict
from pathlib import Path

BIAS = 0x10000  # LinkedOptions::for_elf on the pinned PIEs


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def capture(*args, data=None, seconds=45):
    result = subprocess.run(args, input=data, capture_output=True, timeout=seconds, check=False)
    if result.returncode:
        raise RuntimeError(f"{args[0]} failed: {result.stderr[:1000].decode(errors='replace')}")
    return result.stdout.decode()


def text_section(elf):
    for line in capture("objdump", "-h", elf).splitlines():
        fields = line.split()
        if len(fields) >= 6 and fields[1] == ".text":
            size, address, _, offset = [int(x, 16) for x in fields[2:6]]
            with elf.open("rb") as stream:
                stream.seek(offset)
                data = stream.read(size)
            require(size > 0 and len(data) == size, f"truncated .text in {elf}")
            return address, data
    raise ValueError(f"missing .text in {elf}")


def instructions(elf, symbol, entry, size, text):
    """Cross-check byte boundaries independently of Nirvana's step printer."""
    start = entry - BIAS
    raw = capture(
        "objdump", "-d", "-w", "-Mintel", f"--start-address={start}", f"--stop-address={start + size}", elf
    )
    address, data = text
    require(f"{start:016x} <{symbol}>:" in raw, f"unexpected entry or load bias for {symbol}")
    result = {}
    for line in raw.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", line)
        if not match:
            continue
        pc = int(match[1], 16)
        octets = bytes.fromhex(match[2])
        pos = pc - address
        require(pos >= 0 and data[pos : pos + len(octets)] == octets, f"objdump mismatch at {pc:#x}")
        asm = " ".join(match[3].split())
        result[pc + BIAS] = (octets.hex(" "), asm)
    return result


def frames(debug, source, pcs, source_length):
    """Keep all inline frames in the displayed file. Never read a DWARF path."""
    output = capture(
        "addr2line", "-a", "-f", "-i", "-e", debug, data="".join(f"{pc - BIAS:#x}\n" for pc in pcs).encode()
    )
    groups = re.split(r"^0x([0-9a-f]+)\n", output, flags=re.MULTILINE)
    require(len(groups) == 2 * len(pcs) + 1, "incomplete addr2line result")
    result = {}
    for pc, addr, block in zip(pcs, groups[1::2], groups[2::2], strict=True):
        require(int(addr, 16) + BIAS == pc, f"addr2line order at {pc:#x}")
        rows = block.splitlines()
        require(len(rows) % 2 == 0, f"bad frame at {pc:#x}")
        locations = []
        for func, file_line in zip(rows[::2], rows[1::2], strict=True):
            match = re.fullmatch(r"(.*):(\d+)(?: \(discriminator \d+\))?", file_line)
            if not match or Path(match[1]) != source:
                continue
            number = int(match[2])
            if 0 < number <= source_length and [number, func] not in locations:
                locations.append([number, func])
        result[pc] = locations
    return result


def result_map(raw, code, version):
    extent, sep, result = raw.partition("line\tkind\tpcs\tcode\n")
    head, *table = extent.splitlines()
    require(sep and head == "# " + version, f"mismatched measure_module_region build: {head}")
    rows = {}
    for row in csv.DictReader(table, delimiter="\t"):
        pc = int(row["pc"], 16)
        require(pc not in rows, f"duplicate entry PC {pc:#x}")
        rows[pc] = row
    require(rows, "empty instruction map")
    lines = []
    anchors = []
    for n, line in enumerate(result.splitlines(), 1):
        number, kind, pcs, statement = line.split("\t", 3)
        require(n == int(number), "out-of-order C lines")
        lines.append(statement + "\n")
        if not pcs:
            require(kind == "-", f"missing anchor at C line {n}")
            continue
        addresses = [int(pc, 16) for pc in pcs.split(",")]
        require(kind in ("site", "run", "transfer", "group"), f"unknown anchor at C line {n}")
        require(
            all(pc in rows and rows[pc]["projection"] != "outside" for pc in addresses),
            f"anchor outside the entry projection at C line {n}",
        )
        anchors.append([n, kind, addresses])
    require("".join(lines) == code, "line mapping changed module-result-c")
    return rows, anchors


def local_map(code, symbol, pcs):
    """One machine instruction may occur several times in structured C."""
    signature = re.search(
        rf"^/\* function {re.escape(symbol)} at (0x\w+), size (\d+) \*/$", code, re.MULTILINE
    )
    require(signature and int(signature[1], 16) == min(pcs), f"missing entry header for {symbol}")
    size = int(signature[2])
    first = code.count("\n", 0, signature.start()) + 1
    start = signature.start()
    body = code[start : code.index("\nnv_resume:", start)]
    require("/* function " not in body[1:], f"missing resume table in {symbol}")
    marks = defaultdict(list)
    pattern = re.compile(r"\bif \(!nv_begin_step\(f, (0x[0-9a-f]+)\)\)")
    for number, text in enumerate(body.splitlines(), first):
        match = pattern.search(text)
        if match:
            marks[int(match[1], 16)].append(number)
    require(set(marks) == set(pcs), f"resume PCs differ from the lifted entry for {symbol}")
    return [first, first + len(body.splitlines()) - 1], size, marks


def assemble(symbol, source, elf, debug, text, tools, version):
    nirvana, measure = tools
    raw = capture(measure, elf, symbol, "--result-lines")
    result = capture(nirvana, elf, "--symbol", symbol, "--emit", "module-result-c")
    locals_c = capture(nirvana, elf, "--symbol", symbol, "--emit", "module-locals-c")
    rows, anchors = result_map(raw, result, version)
    body, size, marks = local_map(locals_c, symbol, rows)
    entry = min(rows)
    disassembly = instructions(elf, symbol, entry, size, text)
    original = source.read_bytes().decode()
    locations = frames(debug, source, rows, len(original.splitlines()))
    steps = []
    for pc, row in rows.items():
        require(pc in disassembly, f"unknown instruction {pc:#x}")
        octets, asm = disassembly[pc]
        require(len(octets.split()) == int(row["bytes"]), f"wrong instruction size {pc:#x}")
        steps.append([pc, octets, asm, row["projection"], locations[pc], marks[pc]])
    require(any(locations.values()), f"no lines in {source.name}")
    files = {"original": original, "result": result, "locals": locals_c}
    hashes = {key: sha(data.encode()) for key, data in files.items()}
    trace = dict(
        symbol=symbol,
        file=source.name,
        size=size,
        hashes=hashes,
        steps=steps,
        anchors=anchors,
        body=body,
        **files,
    )
    return trace
