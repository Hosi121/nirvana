#!/usr/bin/env python3
"""Build hash-pinned C program inputs inside a managed experiment directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent.parent


def extract_source(project, archive, destination):
    """Extract a verified corpus archive into a fresh destination."""
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as stream:
            if any(not (destination / item.filename).resolve().is_relative_to(destination)
                   for item in stream.infolist()):
                raise ValueError("archive path traversal")
            stream.extractall(destination)
    else:
        with tarfile.open(archive) as stream:
            stream.extractall(destination, filter="data")
    source = destination / project["source_directory"]
    if "sqlite3_c_sha3_256" in project:
        observed = hashlib.sha3_256((source / "sqlite3.c").read_bytes()).hexdigest()
        if observed != project["sqlite3_c_sha3_256"]:
            raise ValueError("upstream sqlite3.c SHA3 mismatch")
    return source


def compile_command(project, manifest, source, binary):
    inputs = ([source / name for name in project["sources"]] if "sources" in project else
              sorted(path for path in source.glob("*.c") if path.name not in project["exclude_sources"]))
    # Relative source names keep __FILE__ stable across disposable run paths.
    command = [manifest["compiler"], *manifest["flags"], *project.get("extra_flags", []),
               *[str(path.relative_to(source)) for path in inputs],
               "-o", str(binary), *project["libraries"]]
    return inputs, command


def prepare(project, manifest, output):
    destination = output / project["id"]
    destination.mkdir(parents=True)
    url = project["url"]
    with urllib.request.urlopen(url, timeout=60) as response:
        data = response.read(16 * 1024 * 1024 + 1)
    if len(data) > 16 * 1024 * 1024 or hashlib.sha256(data).hexdigest() != project["archive_sha256"]:
        raise ValueError(f"archive size/hash mismatch: {project['id']}")
    archive = destination / url.rsplit("/", 1)[1]
    archive.write_bytes(data)
    source = extract_source(project, archive, destination)
    binary = destination / project["binary"]
    inputs, command = compile_command(project, manifest, source, binary)
    run = subprocess.run(command, cwd=source, capture_output=True, timeout=300)
    (destination / "build.stderr").write_bytes(run.stderr)
    run.check_returncode()
    smoke = [str(binary), *project["smoke_arguments"]]
    native = subprocess.run(smoke, stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
    if native.returncode or native.stdout != project["smoke_stdout"].encode():
        raise ValueError(f"native input smoke failed: {project['id']}")
    record = dict(name=project["id"], url=url, archive_sha256=project["archive_sha256"],
                  build_command=command, build_cwd=str(source),
                  source_lines=sum(len(p.read_bytes().splitlines()) for p in inputs),
                  native_smoke=dict(command=smoke, stdout=native.stdout.decode(), returncode=native.returncode))
    (destination / "build.json").write_text(json.dumps(record, indent=2) + "\n")
    print(project["id"], binary, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--manifest", type=Path, default=ROOT / "tools/corpora/large-programs-v1.json")
    parser.add_argument("--evaluate", action="store_true", help="also run the static audit and the four leaf execution profiles")
    parser.add_argument("--nirvana", type=Path, default=ROOT / "target/debug/nirvana")
    options = parser.parse_args()
    manifest = json.loads(options.manifest.read_text())
    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda project: prepare(project, manifest, output), manifest["projects"]))
    if options.evaluate:
        binaries = [output / project["id"] / project["binary"] for project in manifest["projects"]]
        evaluation = output / "evaluation"
        subprocess.run([sys.executable, str(ROOT / "tools/audit_large_elf.py"), *map(str, binaries),
                        "--output", str(evaluation), "--nirvana", str(options.nirvana.resolve()),
                        "--seconds", "1500"], check=True)
        subprocess.run([sys.executable, str(ROOT / "tools/audit_large_elf.py"), "--verify-checkpoint",
                        str(evaluation / "checkpoint.json")], check=True)
        subprocess.run([sys.executable, str(ROOT / "tools/check_large_elf_leaves.py"),
                        "--audit", str(evaluation / "report.json"), "--inputs", str(output),
                        "--output", str(output / "leaves"), "--checkpoint", str(output / "leaves-checkpoint.json")], check=True)


if __name__ == "__main__":
    main()
