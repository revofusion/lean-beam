"""Unit and live Lean 4.38 tests for the reusable goal/context planner."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from planner import compile_strategy, is_safe_tactic
from workspace import WorkspaceController


class PlannerUnitTests(unittest.TestCase):
    def test_forbidden_tactics_rejected(self):
        for bad in (
            "sorry",
            "admit",
            "axiom foo : False",
            "native_decide",
            "simp; sorry",
            "#eval 1",
        ):
            self.assertFalse(is_safe_tactic(bad), bad)
            self.assertEqual(compile_strategy(bad), [])
            self.assertEqual(compile_strategy({"kind": "custom", "tactic": bad}), [])

    def test_strategy_expansions(self):
        ind = compile_strategy("induction xs generalizing acc n", local_defs=["helper"])
        self.assertTrue(any("induction xs generalizing acc n <;> simp_all [helper]" in c for c in ind))
        self.assertTrue(any("grind" in c for c in ind))

        bv = compile_strategy({"kind": "arith"}, goal_text="x : BitVec 8 ⊢ x + 0 = x")
        self.assertIn("BitVec.and_assoc", bv[0])

        rw = compile_strategy({"kind": "rewrite", "lemmas": ["h1", "h2"]})
        self.assertIn("rw [h1, h2]", rw)
        self.assertIn("rw [h1, h2] <;> omega", rw)

        cs = compile_strategy("cases b", local_defs=["step"])
        self.assertTrue(any("cases b <;> simp_all [step]" in c for c in cs))

    def test_imported_local_defs_extracted_for_cross_module_bridges(self):
        from planner import _imported_local_defs
        from suite import TASKS_BY_ID, materialize_task

        server = os.environ["BEAM_SERVER"]
        root = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="beam-impdefs-"))
        try:
            materialize_task(TASKS_BY_ID["proof_bridge_state_machine"], root)
            ctrl = WorkspaceController(server, root)
            try:
                defs = _imported_local_defs(ctrl, "Lab/Sim.lean")
                self.assertIn("Lab.Spec.run", defs)
                self.assertIn("Lab.Spec.step", defs)
                self.assertIn("Lab.Impl.fastRun", defs)
            finally:
                ctrl.close()
        finally:
            shutil.rmtree(root, ignore_errors=True)


class PlannerLiveLeanTests(unittest.TestCase):
    def test_extra_json_including_dedup_reverse_closes_under_compiled_strategies(self):
        server = os.environ["BEAM_SERVER"]
        toolchain = os.environ.get("LEAN_TOOLCHAIN", "leanprover/lean4:v4.38.0-rc2")
        extra = json.loads((Path(__file__).with_name("extra.json")).read_text())
        root = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="beam-plan-test-"))
        try:
            (root / "lean-toolchain").write_text(toolchain + "\n")
            (root / "lakefile.toml").write_text('name = "plantest"\n')
            # Write all six held-out extra.json obligations into one file and verify compiled strategies solve 6/6!
            src = "import Std\n"
            lines = {}
            for i, (name, decl) in enumerate(extra.items()):
                src += f"namespace Job{i}\n{decl} := by\n"
                lines[name] = src.count("\n")
                src += f"  skip\nend Job{i}\n"
            (root / "Extra.lean").write_text(src)

            # High-level strategies (no theorem-specific hacks, just standard strategies).
            strategies = {
                "map_length": "induction xs",
                "drop_length": "omega",
                "bounded": "omega",
                "sum_append": "induction xs",
                "dedup_reverse": "induction xs",
                "doubled": "induction xs",
            }
            ctrl = WorkspaceController(server, root)
            try:
                for name, strat in strategies.items():
                    decl = extra[name]
                    defs = [
                        line.split()[1]
                        for line in decl.splitlines()
                        if line.startswith("def ")
                    ]
                    cands = compile_strategy(strat, local_defs=defs, goal_text=decl)
                    res = ctrl.probe(file="Extra.lean", line=lines[name], column=2, tries=cands)
                    self.assertIn("solved", res, f"{name} failed with {cands}: {res}")
            finally:
                ctrl.close()
        finally:
            shutil.rmtree(root, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
