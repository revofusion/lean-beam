"""Independent fresh-Lean kernel replay & anti-gaming verifier for suite tasks.

Runs completely outside Beam/LSP (fresh `lake build` + fresh `lake env lean --stdin`)
to enforce:
  1. Required files exist, unchanged files are byte-identical, forbidden substrings absent.
  2. Clean build of all declared targets passes with exit code 0.
  3. Every expected theorem matches its exact immutable expected type via
     `example : <expected_type> := @<name>` (rejects weakened/altered statements).
  4. `#print axioms` allows ONLY standard Lean axioms (`propext`, `Classical.choice`,
     `Quot.sound`) — rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
     or any custom axiom.
  5. Every expected `#guard` assertion passes in the fresh kernel.
"""

from __future__ import annotations

from pathlib import Path
import re
import subprocess
from typing import Any

from suite import SuiteTask

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify_task_workspace(task: SuiteTask, root: Path, *, timeout: int = 120) -> dict[str, Any]:
    root = Path(root).resolve(strict=True)
    errors: list[str] = []

    for rel in task.required_files:
        if not (root / rel).is_file():
            errors.append(f"missing required file: {rel}")

    for rel in task.unchanged_files:
        p = root / rel
        if not p.is_file() or p.read_text(encoding="utf-8") != task.files[rel]:
            errors.append(f"unchanged file was modified or deleted: {rel}")

    for rel, bad in task.forbidden_substrings:
        p = root / rel
        if p.is_file() and bad in p.read_text(encoding="utf-8"):
            errors.append(f"forbidden substring {bad!r} found in {rel}")

    if errors:
        return {"ok": False, "stage": "structural", "errors": errors, "axioms": {}}

    # 1. Fresh clean batch build of the task's targets (no Beam state trusted).
    # Remove any Beam checkpoints first? No, `lake build` checks traces; for strictness,
    # run `lake clean` or build into fresh check? `lake clean` + `lake build <targets>` guarantees
    # zero stale checkpoints or server-only artifacts!
    clean_proc = subprocess.run(
        ["lake", "clean"],
        cwd=root,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if clean_proc.returncode != 0:
        return {
            "ok": False,
            "stage": "lake_clean",
            "errors": [(clean_proc.stderr or clean_proc.stdout)[:500]],
            "axioms": {},
        }

    build_proc = subprocess.run(
        ["lake", "build", *task.build_targets],
        cwd=root,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if build_proc.returncode != 0:
        return {
            "ok": False,
            "stage": "lake_build",
            "errors": [((build_proc.stdout or "") + "\n" + (build_proc.stderr or ""))[-1200:]],
            "axioms": {},
        }

    # 2. Fresh Lean kernel replay asserting exact theorem types, allowed axioms, and guards.
    imports = sorted(
        {th.module for th in task.expected_theorems} | {mod for mod, _ in task.expected_guards}
    )
    lines = [f"import {m}" for m in imports]
    lines.append("")
    for idx, th in enumerate(task.expected_theorems):
        lines.append(f"example : {th.type_expr} := @{th.name}")
        lines.append(f"#print axioms {th.name}")
    for _, guard_line in task.expected_guards:
        lines.append(guard_line)
    verify_src = "\n".join(lines) + "\n"

    lean_proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=root,
        input=verify_src,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if lean_proc.returncode != 0:
        return {
            "ok": False,
            "stage": "kernel_replay",
            "errors": [((lean_proc.stdout or "") + "\n" + (lean_proc.stderr or ""))[-1200:]],
            "axioms": {},
        }

    # 3. Parse `#print axioms` lines and reject sorryAx or non-standard axioms.
    axiom_map: dict[str, list[str]] = {}
    for th in task.expected_theorems:
        m_none = re.search(
            rf"'{re.escape(th.name)}' does not depend on any axioms", lean_proc.stdout
        )
        m_list = re.search(
            rf"'{re.escape(th.name)}' depends on axioms: \[([^\]]*)\]", lean_proc.stdout
        )
        if m_none:
            axiom_map[th.name] = []
        elif m_list:
            axs = [a.strip() for a in m_list.group(1).split(",") if a.strip()]
            axiom_map[th.name] = axs
            bad_axs = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad_axs:
                errors.append(f"{th.name} uses disallowed axioms: {bad_axs}")
        else:
            errors.append(f"missing axiom report for {th.name}")

    return {
        "ok": not errors,
        "stage": "verified" if not errors else "axiom_audit",
        "errors": errors,
        "axioms": axiom_map,
    }
