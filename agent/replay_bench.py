"""Deterministic paired replay benchmark across all 14 held-out tasks in `agent/suite.py`.

Directly replays trace-observed multi-file and proof-probe sequences (including realistic
failed-attempt -> diagnostic -> repair loops, multi-file edits, consumer rechecks, module
splits, import visibility fixes, #guard fixes, and tactic probes) across four real backends
on pinned Lean 4.38.0-rc2:
  1. `plain-lake`:     sequential file reads + `lake env lean` / `lake build` per step
  2. `lean-lsp-mcp`:   `lean-lsp-mcp` stdio MCP (`lean_build`, `lean_diagnostic_messages`,
                       `lean_goal`, `lean_multi_attempt`)
  3. `upstream-beam`:  upstream `lean-beam-mcp --toolset core` (`lean_save`, `lean_refresh`,
                       `lean_todo`, `lean_update`, `lean_run_at`)
  4. `workspace-beam`: `agent/workspace.py` (`context`, batched `probe`, `edit_and_check`/`check`)

Zero model variance; every completed workspace is verified independently by fresh
`lake clean && lake build` + exact-statement / allowed-axioms `lake env lean --stdin`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any

from bench_multi import StdioMcpClient, _parse_mcp_text
from compact import closed
from replay_suite import verify_task_workspace
from suite import TASKS, TASKS_BY_ID, SuiteTask, materialize_task

AGENT_DIR = Path(__file__).resolve().parent
DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.38.0-rc2"


@dataclass(frozen=True)
class ProofSlot:
    file: str
    line: int  # 0-based line containing `sorry`
    col: int
    candidates: tuple[str, ...]  # ordered candidates; last element is the valid proof


@dataclass(frozen=True)
class ReplayScript:
    task_id: str
    # Initial inspection files
    inspect_files: tuple[str, ...]
    # Optional first (failing) edit step simulating real trace EDIT -> BUILD(fail) -> EDIT loops
    failing_edits: tuple[dict[str, Any], ...] = ()
    # Winning multi-file edits (non-proof or complete edits)
    winning_edits: tuple[dict[str, Any], ...] = ()
    # Tactic probe slots (for proof tasks or post-edit sorry closures)
    proof_slots: tuple[ProofSlot, ...] = ()


# Deterministic replay scripts covering all 14 held-out tasks in `agent/suite.py`.
SCRIPTS: dict[str, ReplayScript] = {
    "dep_sig_change_repair": ReplayScript(
        task_id="dep_sig_change_repair",
        inspect_files=("Lab/Config.lean", "Lab/Compute.lean", "Lab/Verify.lean"),
        failing_edits=(
            {"file": "Lab/Compute.lean", "old": "budget = 10", "new": "budget = 11"},
        ),
        winning_edits=(
            {"file": "Lab/Compute.lean", "old": "budget = 11", "new": "budget = 12"},
        ),
        proof_slots=(
            ProofSlot(
                file="Lab/Verify.lean",
                line=5,
                col=2,
                candidates=(
                    "rfl",
                    "simp",
                    "omega",
                    "have h1 := Lab.Compute.alloc_le x; have h2 := Lab.Compute.alloc_le y; simp [Lab.Config.budget] at h1 h2; omega",
                ),
            ),
        ),
    ),
    "public_import_shake_repair": ReplayScript(
        task_id="public_import_shake_repair",
        inspect_files=("Lab/Types.lean", "Lab/Bridge.lean", "Lab/Client.lean"),
        failing_edits=(
            {"file": "Lab/Client.lean", "old": "public import Lab.Bridge", "new": "public import Lab.Bridge\nimport Lab.Types"},
        ),
        winning_edits=(
            {"file": "Lab/Client.lean", "old": "import Lab.Types", "new": "public import Lab.Types"},
        ),
        proof_slots=(
            ProofSlot(
                file="Lab/Client.lean",
                line=6,
                col=2,
                candidates=(
                    "rfl",
                    "omega",
                    "simp [Lab.Types.bump, Lab.Bridge.headerBytes]",
                ),
            ),
        ),
    ),
    "transitive_consumer_chain": ReplayScript(
        task_id="transitive_consumer_chain",
        inspect_files=("Lab/Core.lean", "Lab/Layer1.lean", "Lab/Layer2.lean", "Lab/App.lean"),
        failing_edits=(
            {"file": "Lab/Core.lean", "old": "2 * x + 1", "new": "2 * x + 2"},
        ),
        winning_edits=(
            {"file": "Lab/Core.lean", "old": "2 * x + 2", "new": "2 * x"},
        ),
        proof_slots=(
            ProofSlot(
                file="Lab/Layer2.lean",
                line=4,
                col=2,
                candidates=(
                    "rfl",
                    "decide",
                    "simp [Lab.Layer1.shiftEven, Lab.Core.scaleEven] <;> omega",
                ),
            ),
        ),
    ),
    "module_split_reexport": ReplayScript(
        task_id="module_split_reexport",
        inspect_files=("Lab/Ledger.lean", "Lab/Audit.lean"),
        winning_edits=(
            {
                "file": "Lab/Ledger/Types.lean",
                "content": (
                    "module\n"
                    "namespace Lab.Ledger\n"
                    "public structure Account where\n"
                    "  balance : Nat\n"
                    "deriving Repr, DecidableEq\n"
                    "@[expose] public def credit (a : Account) (n : Nat) : Account :=\n"
                    "  { balance := a.balance + n }\n"
                    "@[expose] public def debit (a : Account) (n : Nat) : Account :=\n"
                    "  { balance := a.balance - n }\n"
                    "end Lab.Ledger\n"
                ),
            },
            {
                "file": "Lab/Ledger/Laws.lean",
                "content": (
                    "module\n"
                    "public import Lab.Ledger.Types\n"
                    "namespace Lab.Ledger\n"
                    "public theorem credit_debit_cancel (a : Account) (n : Nat) :\n"
                    "    (debit (credit a n) n).balance = a.balance := by\n"
                    "  sorry\n"
                    "public theorem debit_le (a : Account) (n : Nat) :\n"
                    "    (debit a n).balance ≤ a.balance := by\n"
                    "  sorry\n"
                    "end Lab.Ledger\n"
                ),
            },
            {
                "file": "Lab/Ledger.lean",
                "content": (
                    "module\n"
                    "public import Lab.Ledger.Types\n"
                    "public import Lab.Ledger.Laws\n"
                ),
            },
        ),
        proof_slots=(
            ProofSlot("Lab/Ledger/Laws.lean", 5, 2, ("rfl", "decide", "simp [credit, debit]")),
            ProofSlot("Lab/Ledger/Laws.lean", 8, 2, ("rfl", "decide", "simp [debit] <;> omega")),
        ),
    ),
    "module_split_extract_helpers": ReplayScript(
        task_id="module_split_extract_helpers",
        inspect_files=("Lab/Queue.lean", "Lab/QueueUse.lean"),
        winning_edits=(
            {
                "file": "Lab/Queue/Size.lean",
                "content": (
                    "module\n"
                    "namespace Lab.Queue\n"
                    "public structure Q where\n"
                    "  front : List Nat\n"
                    "  back : List Nat\n"
                    "deriving Repr, DecidableEq\n"
                    "@[expose] public def size (q : Q) : Nat := q.front.length + q.back.length\n"
                    "@[expose] public def enq (q : Q) (x : Nat) : Q := { q with back := x :: q.back }\n"
                    "@[expose] public def deq (q : Q) : Q :=\n"
                    "  match q.front with\n"
                    "  | _ :: rest => { q with front := rest }\n"
                    "  | [] => match q.back.reverse with\n"
                    "    | _ :: rest => { front := rest, back := [] }\n"
                    "    | [] => q\n"
                    "public theorem enq_size (q : Q) (x : Nat) : size (enq q x) = size q + 1 := by\n"
                    "  sorry\n"
                    "public theorem deq_size_le (q : Q) : size (deq q) ≤ size q := by\n"
                    "  sorry\n"
                    "end Lab.Queue\n"
                ),
            },
            {
                "file": "Lab/Queue.lean",
                "content": "module\npublic import Lab.Queue.Size\n",
            },
        ),
        proof_slots=(
            ProofSlot("Lab/Queue/Size.lean", 15, 2, ("rfl", "omega", "simp [size, enq] <;> omega")),
            ProofSlot(
                "Lab/Queue/Size.lean",
                17,
                2,
                (
                    "rfl",
                    "omega",
                    "simp [size, deq]",
                    "cases h : q.front with\n  | cons hd tl => simp [size, deq, h] <;> omega\n  | nil =>\n    simp only [size, deq, h, List.length_nil, Nat.zero_add]\n    cases hr : q.back.reverse with\n    | nil => simp [h]\n    | cons hd tl =>\n      have hlen : q.back.reverse.length = q.back.length := List.length_reverse\n      rw [hr] at hlen; simp at hlen; simp <;> omega",
                ),
            ),
        ),
    ),
    "proof_bridge_state_machine": ReplayScript(
        task_id="proof_bridge_state_machine",
        inspect_files=("Lab/Spec.lean", "Lab/Impl.lean", "Lab/Sim.lean"),
        proof_slots=(
            ProofSlot("Lab/Sim.lean", 6, 2, ("rfl", "omega", "simp [Lab.Spec.step, Lab.Impl.fastRun]")),
            ProofSlot(
                "Lab/Sim.lean",
                9,
                2,
                (
                    "rfl",
                    "simp",
                    "induction n <;> simp [Lab.Spec.run]",
                    "induction n generalizing s with\n  | zero => simp [Lab.Spec.run, Lab.Impl.fastRun]\n  | succ n ih =>\n    simp [Lab.Spec.run, Lab.Spec.step, Lab.Impl.fastRun, ih, Nat.succ_mul]\n    omega",
                ),
            ),
        ),
    ),
    "proof_bridge_codec_roundtrip": ReplayScript(
        task_id="proof_bridge_codec_roundtrip",
        inspect_files=("Lab/Ast.lean", "Lab/Codec.lean", "Lab/CodecProof.lean"),
        proof_slots=(
            ProofSlot("Lab/CodecProof.lean", 5, 2, ("rfl", "simp", "cases op <;> rfl")),
            ProofSlot("Lab/CodecProof.lean", 8, 2, ("rfl", "omega", "induction ops <;> simp_all [Lab.Codec.encodeAll]")),
        ),
    ),
    "arith_bounds_and_div": ReplayScript(
        task_id="arith_bounds_and_div",
        inspect_files=("Lab/ArithBounds.lean",),
        proof_slots=(
            ProofSlot("Lab/ArithBounds.lean", 6, 2, ("rfl", "omega", "unfold clamp; split <;> (try split) <;> omega")),
            ProofSlot("Lab/ArithBounds.lean", 9, 2, ("rfl", "simp", "exact ⟨by rw [Nat.mul_comm]; exact Nat.div_add_mod n k, Nat.mod_lt n hk⟩")),
            ProofSlot("Lab/ArithBounds.lean", 12, 2, ("rfl", "decide", "omega")),
        ),
    ),
    "bitvec_mask_laws": ReplayScript(
        task_id="bitvec_mask_laws",
        inspect_files=("Lab/BitLaws.lean",),
        proof_slots=(
            ProofSlot("Lab/BitLaws.lean", 3, 2, ("rfl", "omega", "simp [BitVec.and_assoc]")),
            ProofSlot("Lab/BitLaws.lean", 5, 2, ("rfl", "omega", "simp [BitVec.xor_assoc]")),
            ProofSlot("Lab/BitLaws.lean", 8, 2, ("rfl", "omega", "simp [BitVec.and_assoc]")),
        ),
    ),
    "case_split_option_sum": ReplayScript(
        task_id="case_split_option_sum",
        inspect_files=("Lab/BranchProofs.lean",),
        proof_slots=(
            ProofSlot("Lab/BranchProofs.lean", 6, 2, ("rfl", "omega", "simp [safeSub] at h; rcases h with ⟨h1, rfl⟩; omega")),
            ProofSlot("Lab/BranchProofs.lean", 11, 2, ("rfl", "omega", "cases x <;> rfl")),
            ProofSlot("Lab/BranchProofs.lean", 13, 2, ("rfl", "omega", "cases b <;> rfl")),
        ),
    ),
    "rewrite_broken_proofs": ReplayScript(
        task_id="rewrite_broken_proofs",
        inspect_files=("Lab/RingDefs.lean", "Lab/RewriteRepair.lean"),
        winning_edits=(
            {
                "file": "Lab/RewriteRepair.lean",
                "old": "  rw [← h]\n",
                "new": "  sorry\n",
            },
            {
                "file": "Lab/RewriteRepair.lean",
                "old": "  rw [Lab.RingDefs.poly_zero]\n",
                "new": "  sorry\n",
            },
            {
                "file": "Lab/RewriteRepair.lean",
                "old": "  induction xs <;> simp\n",
                "new": "  sorry\n",
            },
        ),
        proof_slots=(
            ProofSlot("Lab/RewriteRepair.lean", 4, 2, ("rfl", "omega", "rw [Lab.RingDefs.poly_zero, h]")),
            ProofSlot("Lab/RewriteRepair.lean", 7, 2, ("rfl", "omega", "rw [Lab.RingDefs.poly_add, Nat.add_comm]")),
            ProofSlot("Lab/RewriteRepair.lean", 10, 2, ("rfl", "simp", "induction xs generalizing acc <;> simp_all <;> omega")),
        ),
    ),
    "list_induction_generalized": ReplayScript(
        task_id="list_induction_generalized",
        inspect_files=("Lab/ListProps.lean",),
        proof_slots=(
            ProofSlot("Lab/ListProps.lean", 3, 2, ("rfl", "omega", "induction xs <;> simp_all <;> grind")),
            ProofSlot("Lab/ListProps.lean", 6, 2, ("rfl", "omega", "simp [List.filter_append]")),
            ProofSlot("Lab/ListProps.lean", 9, 2, ("rfl", "simp", "induction xs generalizing b <;> simp_all [Nat.add_assoc]")),
        ),
    ),
    "guard_tests_and_fix": ReplayScript(
        task_id="guard_tests_and_fix",
        inspect_files=("Lab/Expr.lean", "Lab/ExprTests.lean"),
        failing_edits=(
            {"file": "Lab/Expr.lean", "old": "eval b - eval a", "new": "eval a + eval b"},
        ),
        winning_edits=(
            {"file": "Lab/Expr.lean", "old": "eval a + eval b\nend", "new": "eval a - eval b\nend"},
        ),
        proof_slots=(
            ProofSlot("Lab/ExprTests.lean", 6, 2, ("rfl", "omega", "simp [Lab.Expr.eval, Nat.add_comm]")),
        ),
    ),
    "lean438_compat_build_repair": ReplayScript(
        task_id="lean438_compat_build_repair",
        inspect_files=("Lab/CompatCore.lean", "Lab/CompatUse.lean"),
        failing_edits=(
            {"file": "Lab/CompatUse.lean", "old": "import Lab.CompatCore", "new": "public import Lab.CompatCore"},
        ),
        winning_edits=(
            {"file": "Lab/CompatCore.lean", "old": "public def doubleVal", "new": "@[expose] public def doubleVal"},
        ),
        proof_slots=(
            ProofSlot("Lab/CompatUse.lean", 5, 2, ("rfl", "decide", "simp [Lab.CompatCore.doubleVal]")),
        ),
    ),
}


def _apply_edit_list(root: Path, edits: tuple[dict[str, Any], ...]) -> list[str]:
    touched = []
    for ed in edits:
        p = root / ed["file"]
        if "content" in ed:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(ed["content"], encoding="utf-8")
        else:
            txt = p.read_text(encoding="utf-8")
            assert txt.count(ed["old"]) == 1, (ed["file"], ed["old"])
            p.write_text(txt.replace(ed["old"], ed["new"], 1), encoding="utf-8")
        touched.append(ed["file"])
    return sorted(set(touched))


def _replace_sorry(root: Path, slot: ProofSlot, proof: str) -> None:
    p = root / slot.file
    lines = p.read_text(encoding="utf-8").splitlines(keepends=True)
    orig = lines[slot.line]
    indent = orig[: len(orig) - len(orig.lstrip(" "))]
    rendered = proof.replace("\n", "\n" + indent)
    assert "sorry" in orig, (slot.file, slot.line, orig)
    lines[slot.line] = orig.replace("sorry", rendered, 1)
    p.write_text("".join(lines), encoding="utf-8")


def _run_plain_lake(task: SuiteTask, script: ReplayScript, proj: Path) -> tuple[int, int]:
    """Simulate plain-CLI agent workflow: read files + sequential edits + lake env lean probes + lake build."""
    steps = 0
    payload_bytes = 0

    # 1. Sequential file reads (observed READ -> READ -> READ pattern)
    for rel in script.inspect_files:
        txt = (proj / rel).read_text(encoding="utf-8")
        steps += 1
        payload_bytes += len(txt.encode())

    def lake_build() -> None:
        nonlocal steps, payload_bytes
        r = subprocess.run(["lake", "build"], cwd=proj, capture_output=True, text=True, timeout=120)
        steps += 1
        payload_bytes += len((r.stdout + r.stderr).encode())

    # 2. Optional failing edit -> lake build loop
    if script.failing_edits:
        for ed in script.failing_edits:
            _apply_edit_list(proj, (ed,))
            steps += 1
        lake_build()

    # 3. Winning edits (sequential) + lake build
    if script.winning_edits:
        for ed in script.winning_edits:
            _apply_edit_list(proj, (ed,))
            steps += 1
        lake_build()
    else:
        # Ensure dependencies are built before lake env lean probes
        lake_build()

    # 4. Proof search via `lake env lean --stdin` (observed EDIT -> LEAN -> EDIT pattern: 664 calls!)
    for slot in script.proof_slots:
        orig_text = (proj / slot.file).read_text(encoding="utf-8")
        winner = None
        for cand in slot.candidates:
            lines = orig_text.splitlines(keepends=True)
            indent = lines[slot.line][: len(lines[slot.line]) - len(lines[slot.line].lstrip(" "))]
            lines[slot.line] = lines[slot.line].replace("sorry", cand.replace("\n", "\n" + indent), 1)
            r = subprocess.run(
                ["lake", "env", "lean", "--stdin"],
                cwd=proj,
                input="".join(lines),
                capture_output=True,
                text=True,
                timeout=60,
            )
            steps += 1
            payload_bytes += len((r.stdout + r.stderr).encode())
            if r.returncode == 0:
                winner = cand
                break
        assert winner is not None, f"plain-lake found no winner for {task.id}:{slot.file}:{slot.line}"
        _replace_sorry(proj, slot, winner)
        steps += 1  # edit file

    # 5. Final lake build check
    lake_build()
    return steps, payload_bytes


def _run_lsp_mcp(task: SuiteTask, script: ReplayScript, proj: Path, lsp_server: str) -> tuple[int, int, int]:
    cli = StdioMcpClient([lsp_server, "--lean-project-path", str(proj)], proj)
    extra_steps = 0
    try:
        # Initial build + diagnostic inspection
        cli.call_tool("lean_build", {"lean_project_path": str(proj)})
        for rel in script.inspect_files:
            cli.call_tool("lean_diagnostic_messages", {"file_path": str(proj / rel)})

        if script.failing_edits:
            for ed in script.failing_edits:
                _apply_edit_list(proj, (ed,))
                extra_steps += 1
            cli.call_tool("lean_build", {"lean_project_path": str(proj)})
            for rel in script.inspect_files:
                cli.call_tool("lean_diagnostic_messages", {"file_path": str(proj / rel)})

        if script.winning_edits:
            for ed in script.winning_edits:
                _apply_edit_list(proj, (ed,))
                extra_steps += 1
            cli.call_tool("lean_build", {"lean_project_path": str(proj)})

        for slot in script.proof_slots:
            cli.call_tool("lean_goal", {"file_path": str(proj / slot.file), "line": slot.line + 1})
            r = _parse_mcp_text(
                cli.call_tool(
                    "lean_multi_attempt",
                    {
                        "file_path": str(proj / slot.file),
                        "line": slot.line + 1,
                        "snippets": list(slot.candidates),
                    },
                )
            )
            winner = None
            for item in r.get("items", []):
                if item.get("goals") == [] and not any(
                    d.get("severity") == "error" for d in item.get("diagnostics", [])
                ):
                    winner = item["snippet"]
                    break
            assert winner is not None, f"lean-lsp-mcp found no winner for {task.id}:{slot.file}:{slot.line}"
            _replace_sorry(proj, slot, winner)
            extra_steps += 1

        cli.call_tool("lean_build", {"lean_project_path": str(proj)})
        return cli.calls + extra_steps, cli.payload_bytes, cli.schema_bytes
    finally:
        cli.close()


def _run_upstream_beam(task: SuiteTask, script: ReplayScript, proj: Path, beam_server: str) -> tuple[int, int, int]:
    cli = StdioMcpClient([beam_server, "--toolset", "core"], proj)
    ws = {"root": str(proj)}
    extra_steps = 0
    try:
        def sync_all(files: tuple[str, ...]) -> None:
            for rel in files:
                if not (proj / rel).is_file():
                    continue
                r = cli.call_tool("lean_save", {"workspace": ws, "path": rel})
                if r.get("isError"):
                    cli.call_tool("lean_refresh", {"workspace": ws, "path": rel})

        sync_all(script.inspect_files)

        if script.failing_edits:
            for ed in script.failing_edits:
                _apply_edit_list(proj, (ed,))
                extra_steps += 1
            sync_all(script.inspect_files)

        if script.winning_edits:
            touched = []
            for ed in script.winning_edits:
                touched.extend(_apply_edit_list(proj, (ed,)))
                extra_steps += 1
            all_files = tuple(dict.fromkeys(list(touched) + list(script.inspect_files)))
            sync_all(all_files)

        for slot in script.proof_slots:
            ver = _parse_mcp_text(cli.call_tool("lean_update", {"workspace": ws, "path": slot.file}))["version"]
            cli.call_tool(
                "lean_goals",
                {"workspace": ws, "path": slot.file, "version": ver, "line": slot.line, "character": slot.col, "mode": "before"},
            )
            winner = None
            for cand in slot.candidates:
                rr = _parse_mcp_text(
                    cli.call_tool(
                        "lean_run_at",
                        {"workspace": ws, "path": slot.file, "version": ver, "line": slot.line, "character": slot.col, "text": cand},
                    )
                )
                if closed(rr):
                    winner = cand
                    break
            assert winner is not None, f"upstream-beam found no winner for {task.id}:{slot.file}:{slot.line}"
            _replace_sorry(proj, slot, winner)
            extra_steps += 1
            cli.call_tool("lean_save", {"workspace": ws, "path": slot.file})

        return cli.calls + extra_steps, cli.payload_bytes, cli.schema_bytes
    finally:
        cli.close()


def _run_workspace_beam(task: SuiteTask, script: ReplayScript, proj: Path, beam_server: str) -> tuple[int, int, int]:
    cli = StdioMcpClient(
        [sys.executable, str(AGENT_DIR / "workspace.py"), str(proj), "--server", beam_server, "--allow-edits"],
        proj,
    )
    try:
        # 1. Single batched context call (graph + decls + errors + todos + source excerpts)
        cli.call_tool("context", {"files": list(script.inspect_files), "include_todos": True, "excerpt_radius": 4})

        # 2. Optional failing edit -> single edit_and_check with consumer recheck
        if script.failing_edits:
            cli.call_tool(
                "edit_and_check",
                {"edits": list(script.failing_edits), "recheck_consumers": "transitive", "include_todos": True},
            )

        # 3. Batched winning multi-file edit -> single edit_and_check with topological save + consumer refresh
        if script.winning_edits:
            cli.call_tool(
                "edit_and_check",
                {"edits": list(script.winning_edits), "recheck_consumers": "transitive", "include_todos": True},
            )

        # 4. Single batched multi-position probe across all proof slots
        if script.proof_slots:
            res = _parse_mcp_text(
                cli.call_tool(
                    "probe",
                    {
                        "probes": [
                            {
                                "file": s.file,
                                "line": s.line,
                                "column": s.col,
                                "tries": list(s.candidates),
                            }
                            for s in script.proof_slots
                        ]
                    },
                )
            )
            results = res.get("results", [])
            assert len(results) == len(script.proof_slots), (task.id, res)
            # Apply all solved proofs in one atomic multi-file edit_and_check!
            by_file: dict[str, list[tuple[ProofSlot, str]]] = {}
            for slot, r in zip(script.proof_slots, results):
                idx = r.get("solved")
                assert idx is not None, f"workspace-beam failed slot {task.id}:{slot.file}:{slot.line}: {r}"
                by_file.setdefault(slot.file, []).append((slot, slot.candidates[idx]))
            proof_edits = []
            for rel, pairs in by_file.items():
                lines = (proj / rel).read_text(encoding="utf-8").splitlines(keepends=True)
                for slot, proof in sorted(pairs, key=lambda x: x[0].line, reverse=True):
                    orig = lines[slot.line]
                    indent = orig[: len(orig) - len(orig.lstrip(" "))]
                    lines[slot.line] = orig.replace("sorry", proof.replace("\n", "\n" + indent), 1)
                proof_edits.append({"file": rel, "content": "".join(lines)})
            chk = _parse_mcp_text(
                cli.call_tool(
                    "edit_and_check",
                    {"edits": proof_edits, "recheck_consumers": "transitive", "include_todos": False},
                )
            )
            assert chk.get("ok"), (task.id, chk)

        return cli.calls, cli.payload_bytes, cli.schema_bytes
    finally:
        cli.close()


def run_one(task: SuiteTask, arm: str, rep: int, beam_server: str, lsp_server: str, toolchain: str) -> dict[str, Any]:
    script = SCRIPTS[task.id]
    proj = Path(tempfile.mkdtemp(dir="/var/tmp", prefix=f"repbench-{arm}-{task.id}-"))
    materialize_task(task, proj, toolchain=toolchain)
    started = time.perf_counter()
    err_msg = None
    steps = 0
    payload_bytes = 0
    schema_bytes = 0
    try:
        if arm == "plain-lake":
            steps, payload_bytes = _run_plain_lake(task, script, proj)
        elif arm == "lean-lsp-mcp":
            steps, payload_bytes, schema_bytes = _run_lsp_mcp(task, script, proj, lsp_server)
        elif arm == "upstream-beam":
            steps, payload_bytes, schema_bytes = _run_upstream_beam(task, script, proj, beam_server)
        elif arm == "workspace-beam":
            steps, payload_bytes, schema_bytes = _run_workspace_beam(task, script, proj, beam_server)
        else:
            raise ValueError(arm)
    except Exception as exc:
        err_msg = f"{type(exc).__name__}: {exc}"
    elapsed = time.perf_counter() - started

    t_ver = time.perf_counter()
    ver = verify_task_workspace(task, proj)
    ver_s = time.perf_counter() - t_ver
    shutil.rmtree(proj, ignore_errors=True)

    return {
        "bench": "deterministic_replay",
        "task": task.id,
        "category": task.category,
        "kind": task.kind,
        "arm": arm,
        "rep": rep,
        "accepted": bool(ver["ok"] and err_msg is None),
        "replay_stage": ver["stage"],
        "replay_errors": ver["errors"],
        "arm_error": err_msg,
        "axioms": ver["axioms"],
        "seconds": round(elapsed, 3),
        "verify_seconds": round(ver_s, 3),
        "steps": steps,
        "payload_bytes": payload_bytes,
        "schema_bytes": schema_bytes,
    }


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--beam-server", default=os.environ.get("BEAM_SERVER", "lean-beam-mcp"))
    p.add_argument("--lsp-server", default=os.environ.get("LSP_SERVER", "lean-lsp-mcp"))
    p.add_argument("--toolchain", default=os.environ.get("LEAN_TOOLCHAIN", DEFAULT_TOOLCHAIN))
    p.add_argument("--arms", default="plain-lake,lean-lsp-mcp,upstream-beam,workspace-beam")
    p.add_argument("--tasks", default="")
    p.add_argument("--reps", type=int, default=1)
    args = p.parse_args()

    arms = [a.strip() for a in args.arms.split(",") if a.strip()]
    selected = [TASKS_BY_ID[t.strip()] for t in args.tasks.split(",") if t.strip()] if args.tasks else list(TASKS)

    rows = []
    for rep in range(args.reps):
        for idx, task in enumerate(selected):
            rot = (idx + rep) % len(arms)
            ordered = arms[rot:] + arms[:rot]
            for arm in ordered:
                row = run_one(task, arm, rep, args.beam_server, args.lsp_server, args.toolchain)
                rows.append(row)
                print(json.dumps(row, ensure_ascii=False), flush=True)

    # Print summary to stderr
    for arm in arms:
        sub = [r for r in rows if r["arm"] == arm]
        wins = sum(r["accepted"] for r in sub)
        tot_s = sum(r["seconds"] for r in sub)
        tot_steps = sum(r["steps"] for r in sub)
        med_s = statistics.median(r["seconds"] for r in sub)
        med_steps = statistics.median(r["steps"] for r in sub)
        tot_bytes = sum(r["payload_bytes"] for r in sub)
        print(
            f"SUMMARY {arm:16s} verified={wins:2d}/{len(sub):2d} "
            f"total_s={tot_s:6.2f} (med {med_s:5.2f}s) "
            f"steps={tot_steps:3d} (med {med_steps:4.1f}) "
            f"payload_bytes={tot_bytes:8d} schema={sub[0]['schema_bytes']}",
            file=sys.stderr,
        )


if __name__ == "__main__":
    main()
