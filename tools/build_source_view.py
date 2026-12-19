#!/usr/bin/env python3
"""Build a standalone source/PC/generated-C viewer from the pinned M0 inputs."""

import argparse
import gzip
import json
import re
import subprocess
from base64 import b64encode
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from prepare_large_elf import ROOT, compile_command, extract_source
from source_view.catalog import ENTRIES
from source_view.references import assemble, capture, require, sha, text_section

ASSETS = Path(__file__).resolve().parent / "source_view"
CORPORA = ROOT / "tools" / "corpora"


def text(path):
    return path.read_text(encoding="utf-8")


def json_text(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def license_text(name, src):
    if name == "sqlite":
        return "\n".join(text(src / "sqlite3.c").splitlines()[:16])
    if name == "lua":
        return "".join(text(src / "lua.h").splitlines(keepends=True)[498:])
    return text(src / ("License" if name == "libyaml" else "LICENSE"))


def prepare(name, root, destination):
    group = "transfer-v1" if name in ("zlib", "libyaml") else "v2"
    meta = json.loads(text(CORPORA / f"large-module-entries-{group}.json"))
    manifest = json.loads(text(CORPORA / meta["build_manifest"]))
    project = next(p for p in manifest["projects"] if p["id"] == name)
    pinned = next(p for p in meta["projects"] if p["id"] == name)
    archive = root / name / project["url"].split("/")[-1]
    elf = root / name / pinned["binary"]
    require(sha(archive.read_bytes()) == project["archive_sha256"], f"archive mismatch: {name}")
    require(sha(elf.read_bytes()) == pinned["sha256"], f"ELF mismatch: {name}")

    destination.mkdir()
    src = extract_source(project, archive, destination)
    debug = destination / "lines.elf"
    _, cmd = compile_command(project, manifest, src, debug)
    cmd[cmd.index("-g0")] = "-g"
    run = subprocess.run(cmd, cwd=src, capture_output=True, timeout=300, check=False)
    if run.returncode:
        raise RuntimeError(f"{name} debug build failed: {run.stderr[:800]!r}")
    original = text_section(elf)
    require(original == text_section(debug), f".text address or bytes differ: {name}")
    provenance = {
        "project": name,
        "release": project["version"],
        "url": project["url"],
        "archive": project["archive_sha256"],
        "elf": pinned["sha256"],
        "text": sha(original[1]),
        "textAddress": original[0],
        "textSize": len(original[1]),
        "compiler": capture(cmd[0], "--version").splitlines()[0],
        "license": license_text(name, src),
    }
    return src, elf, debug, original, provenance


def bundle(name, root, out, tools, version):
    src, elf, debug, machine, meta = prepare(name, root, out / name)
    entries = []
    for symbol, (file, start, label, stops) in ENTRIES[name].items():
        data = assemble(symbol, src / file, elf, debug, machine, tools, version)
        lines = data["original"].splitlines()
        require(re.search(rf"\b{symbol}\s*\(", lines[start - 1]), f"bad definition: {symbol}")
        first = start - int(name == "libyaml")
        end = next(n for n in range(start, len(lines) + 1) if lines[n - 1].rstrip() == "}")
        steps = data["steps"]
        references = {loc[0] for step in steps for loc in step[4]}
        require(all(n in references for n, _ in stops), f"missing reading stop: {symbol}")
        included = sum(step[3] == "included" for step in steps)
        mapped = sum(bool(step[4]) for step in steps)
        info = {
            "project": name,
            "release": meta["release"],
            "symbol": symbol,
            "label": label,
            "size": len(steps),
            "mapped": mapped,
            "included": included,
            "stops": stops,
        }
        data.update(meta=meta, definition=[first, end], version=version)
        blob = gzip.compress(json_text(data).encode(), compresslevel=6, mtime=0)
        (out / f"{symbol}.json.gz").write_bytes(blob)
        print(
            f"{name} {symbol}: {mapped}/{len(steps)} PCs with source, "
            f"{len(data['anchors'])} result anchors, {len(blob)} bytes",
            flush=True,
        )
        entries.append(info)
    return entries


def collect(args):
    out = args.out.resolve()
    out.mkdir(parents=True)
    tools = args.nirvana.resolve(), args.measure.resolve()
    version = capture(tools[0], "--version").strip()
    tool_hashes = [sha(t.read_bytes()) for t in tools]
    print(version, flush=True)

    def generate(name):
        root = args.transfer if name in ("zlib", "libyaml") else args.legacy
        return bundle(name, root.resolve(), out, tools, version)

    # Start the larger debug build early. Preserve catalog order for navigation.
    with ThreadPoolExecutor(max_workers=2) as pool:
        order = sorted(ENTRIES, key=lambda p: p != "sqlite")
        tasks = {name: pool.submit(generate, name) for name in order}
        entries = [entry for name in ENTRIES for entry in tasks[name].result()]
    require([sha(t.read_bytes()) for t in tools] == tool_hashes, "generator changed during capture")
    (out / "catalog.json").write_text(json_text(entries), encoding="utf-8")


def render(out, output):
    entries = json.loads(text(out / "catalog.json"))
    parts = []
    for entry in entries:
        symbol = entry["symbol"]
        require(re.fullmatch(r"\w+", symbol, re.ASCII), "invalid symbol")
        payload = b64encode((out / f"{symbol}.json.gz").read_bytes()).decode()
        parts.append(f'<script type="application/octet-stream" id="data-{symbol}">{payload}</script>')
    catalog = json_text(entries).replace("<", r"\u003c")
    html = text(ASSETS / "index.html")
    files = ["style.css", "editor.js", "mapping.js", "viewer.js"]
    for file in files:
        html = html.replace("{{" + file + "}}", text(ASSETS / file))
    html = html.replace("{{catalog}}", catalog).replace("{{payloads}}", "\n".join(parts))
    output.write_bytes(html.encode())
    print(f"{output} ({output.stat().st_size:,} bytes)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--legacy", type=Path, required=True, help="prepared large-programs-v2 root")
    parser.add_argument(
        "--transfer", type=Path, required=True, help="prepared large-programs-transfer-v1 root"
    )
    parser.add_argument("--nirvana", type=Path, default=ROOT / "target/debug/nirvana")
    parser.add_argument("--measure", type=Path, default=ROOT / "target/debug/examples/measure_module_region")
    parser.add_argument("--out", type=Path, required=True, help="temporary capture directory")
    parser.add_argument("--html", type=Path, required=True, help="standalone deliverable")
    args = parser.parse_args()
    collect(args)
    render(args.out, args.html)


if __name__ == "__main__":
    main()
