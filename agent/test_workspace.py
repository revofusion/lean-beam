"""Unit and live Lean 4.38 integration tests for depgraph and compact workspace tools."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from depgraph import WorkspaceGraph, parse_header, strip_lean_comments
from workspace import WorkspaceController, dispatch


class DepGraphUnitTests(unittest.TestCase):
    def test_strip_comments_and_parse_imports(self):
        src = """
        /- nested /- block comment -/
        import Fake.Commented
        -/
        -- import Fake.LineComment
        module
        public import Foo.Bar
        import Foo.Priv
        meta import Foo.Meta
        public import all Foo.All

        def s := "import Not.An.Import"
        """
        is_mod, edges = parse_header(src)
        self.assertTrue(is_mod)
        self.assertEqual(
            [(e.module, e.is_public, e.is_meta, e.is_all) for e in edges],
            [
                ("Foo.Bar", True, False, False),
                ("Foo.Priv", False, False, False),
                ("Foo.Meta", False, True, False),
                ("Foo.All", True, False, True),
            ],
        )

    def test_topo_and_consumers(self):
        tmp = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="depgraph-unit-"))
        try:
            (tmp / "Pkg").mkdir()
            (tmp / "Pkg" / "A.lean").write_text("def a := 1\n")
            (tmp / "Pkg" / "B.lean").write_text("import Pkg.A\ndef b := a + 1\n")
            (tmp / "Pkg" / "C.lean").write_text("import Pkg.B\ndef c := b + 1\n")
            g = WorkspaceGraph(tmp)
            self.assertEqual(g.local_deps_closure(["Pkg/C.lean"]), ["Pkg/A.lean", "Pkg/B.lean"])
            self.assertEqual(g.direct_consumers(["Pkg/A.lean"]), ["Pkg/B.lean"])
            self.assertEqual(g.transitive_consumers(["Pkg/A.lean"]), ["Pkg/B.lean", "Pkg/C.lean"])
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


class WorkspaceIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = os.environ["BEAM_SERVER"]
        cls.toolchain = os.environ.get("LEAN_TOOLCHAIN", "leanprover/lean4:v4.38.0-rc2")
        cls.root = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="beam-ws-test-"))
        (cls.root / "lean-toolchain").write_text(cls.toolchain + "\n")
        (cls.root / "lakefile.toml").write_text('name = "wstest"\n\n[[lean_lib]]\nname = "Ws"\n')
        (cls.root / "Ws").mkdir()
        (cls.root / "Ws" / "Base.lean").write_text(
            "module\n@[expose] public def baseVal : Nat := 10\n"
            "public theorem base_pos : baseVal > 0 := by decide\n"
        )
        (cls.root / "Ws" / "Mid.lean").write_text(
            "module\npublic import Ws.Base\n"
            "@[expose] public def midVal : Nat := baseVal + 5\n"
            "public theorem mid_ok : midVal > 0 := by decide\n"
        )
        (cls.root / "Ws" / "Top.lean").write_text(
            "module\npublic import Ws.Mid\n"
            "public theorem top_eq : midVal = 15 := rfl\n"
            "public theorem top_base : baseVal = 10 := rfl\n"
        )
        cls.ctrl = WorkspaceController(cls.server, cls.root)

    @classmethod
    def tearDownClass(cls):
        cls.ctrl.close()
        shutil.rmtree(cls.root, ignore_errors=True)

    def test_01_schema_compactness_and_initial_check(self):
        tl = dispatch(self.ctrl, "tools/list", {})
        self.assertEqual([t["name"] for t in tl["tools"]], ["check", "probe", "context"])
        schema_bytes = len(json.dumps(tl).encode())
        # Much smaller than upstream Beam core (~9.8 KB) and lean-lsp-mcp (~49 KB).
        self.assertLess(schema_bytes, 3500)

        res = self.ctrl.check(files=["Ws/Base.lean"], recheck_consumers="transitive")
        self.assertTrue(res["ok"], res)
        self.assertEqual([c["file"] for c in res["consumers"]], ["Ws/Mid.lean", "Ws/Top.lean"])

    def test_02_negative_control_dependency_edit_breaks_transitive_consumer(self):
        # Change baseVal 10 -> 11; Top.lean must fail immediately when checking Base!
        (self.root / "Ws" / "Base.lean").write_text(
            "module\n@[expose] public def baseVal : Nat := 11\n"
            "public theorem base_pos : baseVal > 0 := by decide\n"
        )
        res = self.ctrl.check(files=["Ws/Base.lean"], recheck_consumers="transitive")
        self.assertFalse(res["ok"], res)
        by_file = {r["file"]: r for r in res["consumers"]}
        self.assertTrue(by_file["Ws/Mid.lean"]["ok"], by_file)
        self.assertFalse(by_file["Ws/Top.lean"]["ok"], by_file)
        self.assertTrue(by_file["Ws/Top.lean"]["errors"])

        # Restore Base.lean -> transitive consumers recover cleanly.
        (self.root / "Ws" / "Base.lean").write_text(
            "module\n@[expose] public def baseVal : Nat := 10\n"
            "public theorem base_pos : baseVal > 0 := by decide\n"
        )
        res2 = self.ctrl.check(files=["Ws/Base.lean"], recheck_consumers="transitive")
        self.assertTrue(res2["ok"], res2)

    def test_03_negative_control_public_import_removal_surfaces_breakage(self):
        # Change `public import Ws.Base` -> `import Ws.Base` in Mid.lean while keeping Mid valid
        # (private helper uses baseVal, public midVal stays constant). Top.lean mentions `baseVal`
        # transitively through Mid, so Mid saves cleanly and Top MUST fail on consumer recheck!
        (self.root / "Ws" / "Mid.lean").write_text(
            "module\nimport Ws.Base\n"
            "@[expose] public def midVal : Nat := 15\n"
            "theorem mid_uses_base : baseVal + 5 = midVal := rfl\n"
        )
        res = self.ctrl.check(files=["Ws/Mid.lean"], recheck_consumers="direct")
        self.assertFalse(res["ok"], res)
        self.assertTrue(res["files"][0]["ok"], res)
        self.assertFalse(res["consumers"][0]["ok"], res)

        # Also check that a broken edited file halts consumer propagation (skipped_consumers).
        (self.root / "Ws" / "Mid.lean").write_text(
            "module\nimport Ws.Base\n"
            "@[expose] public def midVal : Nat := baseVal + 5\n"
        )
        res_broken = self.ctrl.check(files=["Ws/Mid.lean"], recheck_consumers="direct")
        self.assertFalse(res_broken["ok"], res_broken)
        self.assertFalse(res_broken["files"][0]["ok"], res_broken)
        self.assertEqual(res_broken.get("skipped_consumers"), ["Ws/Top.lean"])

        # Restore public import.
        (self.root / "Ws" / "Mid.lean").write_text(
            "module\npublic import Ws.Base\n"
            "@[expose] public def midVal : Nat := baseVal + 5\n"
            "public theorem mid_ok : midVal > 0 := by decide\n"
        )
        self.assertTrue(self.ctrl.check(files=["Ws/Mid.lean"], recheck_consumers="direct")["ok"])

    def test_04_module_split_and_deleted_file_invalidation(self):
        # Create a brand-new split submodule Ws/Extra.lean and import it from Top.lean.
        (self.root / "Ws" / "Extra.lean").write_text(
            "module\npublic import Ws.Base\n"
            "@[expose] public def extraVal : Nat := baseVal * 2\n"
        )
        (self.root / "Ws" / "Top.lean").write_text(
            "module\npublic import Ws.Mid\npublic import Ws.Extra\n"
            "public theorem top_eq : midVal = 15 := rfl\n"
            "public theorem top_extra : extraVal = 20 := rfl\n"
        )
        res = self.ctrl.check(files=["Ws/Extra.lean", "Ws/Top.lean"], recheck_consumers="transitive")
        self.assertTrue(res["ok"], res)

        # Negative control: delete Ws/Extra.lean -> stale .olean must be cleaned & Top must fail!
        (self.root / "Ws" / "Extra.lean").unlink()
        res_del = self.ctrl.check(files=["Ws/Top.lean"], recheck_consumers="none")
        self.assertFalse(res_del["ok"], res_del)
        self.assertIn("deleted:Ws/Extra.lean", res_del.get("invalidations", []))

        # Restore Top without Extra.
        (self.root / "Ws" / "Top.lean").write_text(
            "module\npublic import Ws.Mid\n"
            "public theorem top_eq : midVal = 15 := rfl\n"
            "public theorem top_base : baseVal = 10 := rfl\n"
        )
        self.assertTrue(self.ctrl.check(files=["Ws/Top.lean"], recheck_consumers="none")["ok"])

    def test_05_batch_probe_and_context_across_updated_dependency(self):
        (self.root / "Ws" / "ProbeDoc.lean").write_text(
            "import Ws.Base\n"
            "theorem t1 (x : Nat) : x + 0 = x := by\n"
            "  skip\n"
            "theorem t2 : baseVal + 5 = 15 := by\n"
            "  skip\n"
        )
        ctx = self.ctrl.context(files=["Ws/ProbeDoc.lean"])
        self.assertEqual(len(ctx["files"][0]["todos"]), 2)
        res = self.ctrl.probe(
            probes=[
                {"file": "Ws/ProbeDoc.lean", "line": 2, "column": 2, "tries": ["rfl", "omega"]},
                {"file": "Ws/ProbeDoc.lean", "line": 4, "column": 2, "tries": ["rfl", "decide", "omega"]},
            ]
        )
        self.assertEqual(res["results"][0], {"solved": 0})
        self.assertEqual(res["results"][1]["solved"], 0)

        # Path escape negative control.
        with self.assertRaises(ValueError):
            self.ctrl.probe(file="../outside.lean", line=0, column=0)

    def test_06_command_probe_profiling_and_context_excerpts(self):
        # Context returns source excerpts around open todos.
        ctx = self.ctrl.context(files=["Ws/ProbeDoc.lean"], excerpt_radius=2)
        self.assertTrue(ctx["files"][0].get("excerpts"), ctx)

        # Command-mode speculative probe (#check and profiled whole-declaration comparison).
        res_cmd = self.ctrl.probe(
            file="Ws/ProbeDoc.lean",
            line=1,
            column=0,
            mode="command",
            profile=True,
            tries=[
                "theorem t1_alt (x : Nat) : x + 0 = x := rfl",
                "theorem t1_alt2 (x : Nat) : x + 0 = x := by omega",
            ],
        )
        self.assertIn("fastest_ok", res_cmd, res_cmd)
        self.assertEqual(len(res_cmd["runs"]), 2)
        self.assertTrue(all(r["ok"] and "profile" in r for r in res_cmd["runs"]), res_cmd)

        # Tactic-mode profiled comparison returns elapsed_ms and fastest_ok.
        res_prof = self.ctrl.probe(
            file="Ws/ProbeDoc.lean",
            line=2,
            column=2,
            profile=True,
            tries=["rfl", "omega"],
        )
        self.assertIn("solved", res_prof, res_prof)
        self.assertIn("fastest_ok", res_prof, res_prof)
        self.assertEqual(len(res_prof["runs"]), 2)


if __name__ == "__main__":
    unittest.main()
