"""Checks for source location joins used by the offline comparison viewer."""

import base64
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_source_view
from source_view import references


class SourceView(unittest.TestCase):
    def test_projection_checks_version_physical_pcs_and_exact_line_contents(self):
        tsv = (
            "# test\npc\tbytes\tinstruction\tprojection\n"
            "0x10000\t2\tscalar\tincluded\n0x10002\t1\treturn\tstop-before\n"
            "0x10003\t1\tscalar\toutside\nline\tkind\tpcs\tcode\n"
            "1\t-\t\t{\n2\tgroup\t0x10000,0x10002\t\treturn x;\n3\t-\t\t}\n"
        )
        code = "{\n\treturn x;\n}\n"
        rows, anchors = references.result_map(tsv, code, "test")
        self.assertEqual(list(rows), [65536, 65538, 65539])
        self.assertEqual(anchors, [[2, "group", [65536, 65538]]])
        for changed in [
            tsv.replace("# test", "# other"),
            tsv.replace("x;", "y;"),
            tsv.replace("group\t0x10000", "group\t0x10003"),
            tsv.replace("group\t0x10000", "group\t0x10512"),
            tsv.replace("2\tgroup", "1\tgroup"),
        ]:
            with self.assertRaises(ValueError):
                references.result_map(changed, code, "test")

    def test_duplicate_steps_belong_to_the_entry_before_its_resume_table(self):
        code = (
            "/* function demo at 0x10000, size 3 */\n"
            "nv_step_0: if (!nv_begin_step(f, 0x10000)) { return; }\n"
            "nv_step_1: if (!nv_begin_step(f, 0x10002)) { return; }\n"
            "if (!nv_begin_step(f, 0x10002)) { return; }\n"
            "nv_resume:\nif (!nv_begin_step(f, 0x10003)) { return; }\n"
        )
        body, size, marks = references.local_map(code, "demo", [65536, 65538])
        self.assertEqual((body, size), ([1, 4], 3))
        self.assertEqual(marks, {65536: [2], 65538: [3, 4]})
        with self.assertRaises(ValueError):
            references.local_map(code, "demo", [65536, 65538, 65539])

    def test_line_table_retains_inlining_but_omits_unrelated_paths(self):
        frames = (
            "0x0000000000000000\ninner\n/pkg/foo.c:3 (discriminator 2)\n"
            "demo\n/pkg/foo.c:19\n0x0000000000000002\nother\n/unrelated/foo.c:33\n"
        )
        with patch.object(references, "capture", return_value=frames):
            actual = references.frames("debug", Path("/pkg/foo.c"), [65536, 65538], 40)
            self.assertEqual(actual, {65536: [[3, "inner"], [19, "demo"]], 65538: []})
            with self.assertRaises(ValueError):
                references.frames("debug", Path("/pkg/foo.c"), [65536, 65539], 40)

    def test_catalog_and_source_stay_out_of_executable_page_markup(self):
        marker = b'</script><script>alert("not code")</script>'
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            page = out / "test.html"
            (out / "catalog.json").write_text(json.dumps([{"symbol": "safe", "label": marker.decode()}]))
            (out / "safe.json.gz").write_bytes(marker)
            with contextlib.redirect_stdout(io.StringIO()):
                build_source_view.render(out, page)
            rendered = page.read_bytes()
            self.assertNotIn(marker, rendered)
            self.assertIn(base64.b64encode(marker), rendered)
            self.assertNotIn(b"{{", rendered)


if __name__ == "__main__":
    unittest.main()
