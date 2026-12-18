"""Source archives can contain a library and a driver in separate directories."""
import io
import json
from hashlib import sha256
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
import prepare_large_elf


class NestedSources(unittest.TestCase):
    def test_build_uses_relative_paths_even_for_identical_basenames(self):
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w:gz") as archive:
            for path, contents in [
                ("src/unit.c", b"int answer(void) {return 42;}\n"),
                ("test/unit.c", b"int answer(void);\nint main(void) {return answer()!=42;}\n"),
            ]:
                entry = tarfile.TarInfo("pkg/" + path)
                entry.size = len(contents)
                archive.addfile(entry, io.BytesIO(contents))
        project = dict(id="mini", url="https://example.invalid/pkg.tar.gz",
                       archive_sha256=sha256(data.getvalue()).hexdigest(),
                       source_directory="pkg", binary="check",
                       sources=["src/unit.c", "test/unit.c"], libraries=[],
                       smoke_arguments=[], smoke_stdout="")
        data.seek(0)
        with tempfile.TemporaryDirectory() as folder, \
                patch.object(prepare_large_elf.urllib.request, "urlopen", return_value=data):
            root = Path(folder)
            prepare_large_elf.prepare(project, dict(compiler="cc", flags=["-O2"]), root)
            build = json.loads((root / "mini" / "build.json").read_bytes())
            self.assertEqual(build["build_command"][2:4], project["sources"])
            self.assertEqual(build["source_lines"], 3)
            self.assertEqual(build["native_smoke"]["returncode"], 0)

    def test_transfer_set_has_distinct_families_and_preserves_size_strata(self):
        path = TOOLS / "corpora"
        fixed = json.loads((path / "large-module-entries-v2.json").read_bytes())
        test = json.loads((path / "large-module-entries-transfer-v1.json").read_bytes())
        build = json.loads((path / test["build_manifest"]).read_bytes())
        self.assertEqual(test["split"], "holdout")
        self.assertEqual(build["split"], test["split"])
        ids = {p["id"] for p in test["projects"]}
        self.assertTrue(ids.isdisjoint(p["id"] for p in fixed["projects"]))
        self.assertEqual(ids, {p["id"] for p in build["projects"]})
        self.assertEqual(len(ids), 2)
        sizes = []
        for p in test["projects"]:
            self.assertEqual(len(p["entries"]), len(set(p["entries"])))
            self.assertEqual(len(p["entries"]), len(p["symbol_bytes"]))
            sizes.extend(p["symbol_bytes"])
        self.assertEqual(len(sizes), 12)
        self.assertEqual(sum(n >= 1024 for n in sizes), 9)
        self.assertEqual(sum(n >= 4096 for n in sizes), 3)
