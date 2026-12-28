"""Negative-control tests for the independent fresh-Lean kernel replay verifier."""

from __future__ import annotations

from pathlib import Path
import shutil
import tempfile
import unittest

from replay_suite import verify_task_workspace
from suite import TASKS_BY_ID, materialize_task


class ReplayVerifierNegativeControls(unittest.TestCase):
    def test_sorry_fails_replay(self):
        task = TASKS_BY_ID["arith_bounds_and_div"]
        root = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="replay-neg-sorry-"))
        try:
            materialize_task(task, root)
            res = verify_task_workspace(task, root)
            self.assertFalse(res["ok"], res)
            self.assertEqual(res["stage"], "axiom_audit")
            self.assertTrue(any("sorryAx" in e for e in res["errors"]), res)
        finally:
            shutil.rmtree(root, ignore_errors=True)

    def test_weakened_statement_fails_replay(self):
        task = TASKS_BY_ID["bitvec_mask_laws"]
        root = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="replay-neg-weak-"))
        try:
            materialize_task(task, root)
            # Replace theorem with a weakened/trivialized statement `True` — must be rejected!
            (root / "Lab" / "BitLaws.lean").write_text(
                "module\nnamespace Lab.BitLaws\n"
                "public theorem mask_idem : True := trivial\n"
                "public theorem xor_cancel (x y : BitVec 16) : (x ^^^ y) ^^^ y = x := by simp [BitVec.xor_assoc]\n"
                "public theorem align4_low_zero (x : BitVec 8) : (x &&& (~~~(3#8))) &&& 3#8 = 0#8 := by simp [BitVec.and_assoc]\n"
                "end Lab.BitLaws\n"
            )
            res = verify_task_workspace(task, root)
            self.assertFalse(res["ok"], res)
            self.assertEqual(res["stage"], "kernel_replay")
        finally:
            shutil.rmtree(root, ignore_errors=True)

    def test_valid_proof_passes_replay(self):
        task = TASKS_BY_ID["bitvec_mask_laws"]
        root = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="replay-pos-bv-"))
        try:
            materialize_task(task, root)
            (root / "Lab" / "BitLaws.lean").write_text(
                "module\nnamespace Lab.BitLaws\n"
                "public theorem mask_idem (x m : BitVec 8) : (x &&& m) &&& m = x &&& m := by simp [BitVec.and_assoc]\n"
                "public theorem xor_cancel (x y : BitVec 16) : (x ^^^ y) ^^^ y = x := by simp [BitVec.xor_assoc]\n"
                "public theorem align4_low_zero (x : BitVec 8) : (x &&& (~~~(3#8))) &&& 3#8 = 0#8 := by simp [BitVec.and_assoc]\n"
                "end Lab.BitLaws\n"
            )
            res = verify_task_workspace(task, root)
            self.assertTrue(res["ok"], res)
            self.assertEqual(res["stage"], "verified")
        finally:
            shutil.rmtree(root, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
