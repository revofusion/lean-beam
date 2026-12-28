"""Head-to-head multi-file benchmarks: lean-lsp-mcp vs upstream Lean Beam vs modified Beam.

Supports two reproducible modes on pinned Lean 4.38.0-rc2:
  1. `--mode tool`: deterministic multi-file tool benchmark (zero model variance) across
     all 6 arm orderings of `lean-lsp-mcp`, `upstream-beam`, and `workspace-beam`.
  2. `--mode model`: end-to-end model-in-the-loop benchmark across all 14 held-out tasks in
     `agent/suite.py` (no cherry-picking) comparing:
       - `lean-lsp-mcp` (baseline LSP MCP + lake build)
       - `upstream-beam` (baseline upstream lean-beam-mcp core)
       - `compact-beam` (compact dependency-aware interface only -> isolates interface gain)
       - `planner-beam` (compact workspace + reusable goal/context planner -> combined gain)
       - `planner-upstream` (transfer control on proof tasks -> separates planner vs interface gain)
     Every finished workspace is independently verified via fresh `lake clean && lake build`
     and exact-statement / axiom-checked `lake env lean --stdin` replay.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any

from compact import Beam, batch, closed
from depgraph import WorkspaceGraph
from planner import (
    ModelRunner,
    WORKSPACE_EDIT_SYSTEM,
    _apply_proof_at_line,
    _extract_snippet_and_decl,
    is_safe_tactic,
    plan_and_prove_files,
)
from replay_suite import verify_task_workspace
from suite import TASKS, TASKS_BY_ID, SuiteTask, materialize_task
from workspace import WorkspaceController

DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.38.0-rc2"
AGENT_DIR = Path(__file__).resolve().parent


class StdioMcpClient:
    """Minimal JSON-RPC 2.0 MCP client (2025-11-25) tracking calls and visible payload bytes."""

    def __init__(self, cmd: list[str], cwd: Path):
        self.cwd = Path(cwd).resolve()
        self.proc = subprocess.Popen(
            cmd,
            cwd=self.cwd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
        )
        self.seq = 0
        self.calls = 0
        self.payload_bytes = 0
        self.schema_bytes = 0
        try:
            self.rpc(
                "initialize",
                {
                    "protocolVersion": "2025-11-25",
                    "capabilities": {},
                    "clientInfo": {"name": "bench-multi", "version": "1"},
                },
            )
            self._send({"method": "notifications/initialized"})
            tl = self.rpc("tools/list", {})
            self.schema_bytes = len(json.dumps(tl, ensure_ascii=False, separators=(",", ":")).encode())
        except BaseException:
            self.close()
            raise

    def close(self) -> None:
        try:
            if self.proc.stdin:
                self.proc.stdin.close()
        except OSError:
            pass
        try:
            self.proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=5)
        try:
            if self.proc.stdout:
                self.proc.stdout.close()
        except OSError:
            pass

    def _send(self, msg: dict[str, Any]) -> None:
        print(json.dumps({"jsonrpc": "2.0", **msg}), file=self.proc.stdin, flush=True)

    def rpc(self, method: str, params: dict[str, Any]) -> dict[str, Any]:
        self.seq += 1
        sid = self.seq
        self._send({"id": sid, "method": method, "params": params})
        for line in self.proc.stdout:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            if r.get("id") != sid:
                continue
            if "error" in r:
                raise RuntimeError(f"MCP error on {method}: {r['error']}")
            return r["result"]
        raise RuntimeError(f"MCP server exited during {method}")

    def call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        res = self.rpc("tools/call", {"name": name, "arguments": arguments})
        self.calls += 1
        self.payload_bytes += len(
            json.dumps((name, arguments, res.get("content", [])), ensure_ascii=False, separators=(",", ":")).encode()
        )
        return res


def _parse_mcp_text(res: dict[str, Any]) -> Any:
    if isinstance(res.get("structuredContent"), dict):
        sc = res["structuredContent"]
        if list(sc.keys()) == ["result"] and isinstance(sc["result"], dict):
            return sc["result"]
        return sc
    content = res.get("content") or []
    if content and isinstance(content[0], dict) and isinstance(content[0].get("text"), str):
        try:
            return json.loads(content[0]["text"])
        except json.JSONDecodeError:
            return {"raw": content[0]["text"]}
    return {}


# ---------------------------------------------------------------------------
# Part 1: Deterministic Multi-File Tool Benchmark (Zero Model Variance)
# ---------------------------------------------------------------------------

def _init_tool_project(dest: Path, toolchain: str) -> None:
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    (dest / "lean-toolchain").write_text(toolchain + "\n")
    (dest / "lakefile.toml").write_text(
        'name = "toolbench"\ndefaultTargets = ["Lab"]\n\n[[lean_lib]]\nname = "Lab"\nglobs = ["Lab.+"]\n'
    )
    (dest / "Lab").mkdir()
    (dest / "Lab" / "Base.lean").write_text(
        "module\n@[expose] public def baseVal : Nat := 10\n"
    )
    (dest / "Lab" / "Mid.lean").write_text(
        "module\npublic import Lab.Base\n@[expose] public def midVal : Nat := baseVal + 5\n"
    )
    (dest / "Lab" / "Top.lean").write_text(
        "module\npublic import Lab.Mid\n"
        "public theorem top_eq : midVal = 15 := rfl\n"
    )
    (dest / "Lab" / "Probe.lean").write_text(
        "module\n"
        "public theorem probe1 (x : Nat) : x + 0 = x := by\n  sorry\n"
        "public theorem probe2 (a b : Nat) : a + b = b + a := by\n  sorry\n"
    )


def _run_tool_arm(arm: str, rep: int, beam_server: str, lsp_server: str, toolchain: str) -> list[dict[str, Any]]:
    proj = Path(tempfile.mkdtemp(dir="/var/tmp", prefix=f"toolbench-{arm}-{rep}-"))
    rows: list[dict[str, Any]] = []
    try:
        _init_tool_project(proj, toolchain)
        if arm == "lean-lsp-mcp":
            cmd = [lsp_server, "--lean-project-path", str(proj)]
        elif arm == "upstream-beam":
            cmd = [beam_server, "--toolset", "core"]
        elif arm == "workspace-beam":
            cmd = [sys.executable, str(AGENT_DIR / "workspace.py"), str(proj), "--server", beam_server]
        else:
            raise ValueError(arm)

        cli = StdioMcpClient(cmd, proj)
        ws = {"root": str(proj)}

        def measure(workload: str, iteration: int, fn) -> None:
            c0, b0 = cli.calls, cli.payload_bytes
            t0 = time.perf_counter()
            ok = fn()
            ms = (time.perf_counter() - t0) * 1000.0
            row = {
                "bench": "tool",
                "rep": rep,
                "arm": arm,
                "workload": workload,
                "iteration": iteration,
                "cold": iteration == 0,
                "ok": bool(ok),
                "ms": round(ms, 2),
                "calls": cli.calls - c0,
                "visible_bytes": cli.payload_bytes - b0,
                "schema_bytes": cli.schema_bytes,
            }
            rows.append(row)
            print(json.dumps(row), flush=True)

        try:
            # Workload 1: dependency edit (breaking consumer) -> recheck -> restore -> recheck clean.
            # Run 1 cold + 2 warm iterations.
            for it in range(3):
                def wl_dep_recheck() -> bool:
                    # Step A: Break Top via Base edit (10 -> 11)
                    (proj / "Lab" / "Base.lean").write_text(
                        "module\n@[expose] public def baseVal : Nat := 11\n"
                    )
                    if arm == "lean-lsp-mcp":
                        cli.call_tool("lean_build", {"lean_project_path": str(proj)})
                        d_top = _parse_mcp_text(
                            cli.call_tool("lean_diagnostic_messages", {"file_path": str(proj / "Lab" / "Top.lean")})
                        )
                        saw_break = any(i.get("severity") == "error" for i in d_top.get("items", []))
                        (proj / "Lab" / "Base.lean").write_text(
                            "module\n@[expose] public def baseVal : Nat := 10\n"
                        )
                        cli.call_tool("lean_build", {"lean_project_path": str(proj)})
                        d_top2 = _parse_mcp_text(
                            cli.call_tool("lean_diagnostic_messages", {"file_path": str(proj / "Lab" / "Top.lean")})
                        )
                        saw_clean = not any(i.get("severity") == "error" for i in d_top2.get("items", []))
                        return saw_break and saw_clean
                    if arm == "upstream-beam":
                        cli.call_tool("lean_save", {"workspace": ws, "path": "Lab/Base.lean"})
                        cli.call_tool("lean_refresh", {"workspace": ws, "path": "Lab/Mid.lean"})
                        cli.call_tool("lean_save", {"workspace": ws, "path": "Lab/Mid.lean"})
                        r_top = _parse_mcp_text(cli.call_tool("lean_refresh", {"workspace": ws, "path": "Lab/Top.lean"}))
                        saw_break = r_top.get("diagnostics", {}).get("counts", {}).get("error", 0) > 0
                        (proj / "Lab" / "Base.lean").write_text(
                            "module\n@[expose] public def baseVal : Nat := 10\n"
                        )
                        cli.call_tool("lean_save", {"workspace": ws, "path": "Lab/Base.lean"})
                        cli.call_tool("lean_refresh", {"workspace": ws, "path": "Lab/Mid.lean"})
                        cli.call_tool("lean_save", {"workspace": ws, "path": "Lab/Mid.lean"})
                        r_top2 = _parse_mcp_text(cli.call_tool("lean_refresh", {"workspace": ws, "path": "Lab/Top.lean"}))
                        saw_clean = r_top2.get("diagnostics", {}).get("counts", {}).get("error", 0) == 0
                        return saw_break and saw_clean
                    # workspace-beam
                    r1 = _parse_mcp_text(
                        cli.call_tool("check", {"files": ["Lab/Base.lean"], "recheck_consumers": "transitive", "include_todos": False})
                    )
                    saw_break = not r1.get("ok")
                    (proj / "Lab" / "Base.lean").write_text(
                        "module\n@[expose] public def baseVal : Nat := 10\n"
                    )
                    r2 = _parse_mcp_text(
                        cli.call_tool("check", {"files": ["Lab/Base.lean"], "recheck_consumers": "transitive", "include_todos": False})
                    )
                    return saw_break and bool(r2.get("ok"))

                measure("dep_edit_consumer_recheck", it, wl_dep_recheck)

            # Workload 2: batched multi-position tactic probe (7 candidates, late winner at index 6).
            cands1 = ["assumption", "left", "decide", "contradiction", "exfalso", "skip", "rfl"]
            cands2 = ["rfl", "assumption", "left", "decide", "contradiction", "skip", "omega"]
            for it in range(3):
                def wl_probe() -> bool:
                    if arm == "lean-lsp-mcp":
                        r1 = _parse_mcp_text(
                            cli.call_tool(
                                "lean_multi_attempt",
                                {"file_path": str(proj / "Lab" / "Probe.lean"), "line": 3, "snippets": cands1},
                            )
                        )
                        r2 = _parse_mcp_text(
                            cli.call_tool(
                                "lean_multi_attempt",
                                {"file_path": str(proj / "Lab" / "Probe.lean"), "line": 5, "snippets": cands2},
                            )
                        )
                        ok1 = any(
                            item.get("snippet") == "rfl"
                            and item.get("goals") == []
                            and not any(d.get("severity") == "error" for d in item.get("diagnostics", []))
                            for item in r1.get("items", [])
                        )
                        ok2 = any(
                            item.get("snippet") == "omega"
                            and item.get("goals") == []
                            and not any(d.get("severity") == "error" for d in item.get("diagnostics", []))
                            for item in r2.get("items", [])
                        )
                        return ok1 and ok2
                    if arm == "upstream-beam":
                        ver = _parse_mcp_text(cli.call_tool("lean_update", {"workspace": ws, "path": "Lab/Probe.lean"}))["version"]
                        solved = []
                        for line_i, cands in ((2, cands1), (4, cands2)):
                            hit = None
                            for j, t in enumerate(cands):
                                rr = _parse_mcp_text(
                                    cli.call_tool(
                                        "lean_run_at",
                                        {"workspace": ws, "path": "Lab/Probe.lean", "version": ver, "line": line_i, "character": 2, "text": t},
                                    )
                                )
                                if closed(rr):
                                    hit = j
                                    break
                            solved.append(hit)
                        return solved == [6, 6]
                    # workspace-beam: single batched multi-position probe call
                    res = _parse_mcp_text(
                        cli.call_tool(
                            "probe",
                            {
                                "probes": [
                                    {"file": "Lab/Probe.lean", "line": 2, "column": 2, "tries": cands1},
                                    {"file": "Lab/Probe.lean", "line": 4, "column": 2, "tries": cands2},
                                ]
                            },
                        )
                    )
                    return [r.get("solved") for r in res.get("results", [])] == [6, 6]

                measure("multi_pos_tactic_probe", it, wl_probe)

            # Workload 3: module split (add new submodule Extra.lean + import from Top.lean + check).
            def wl_module_split() -> bool:
                (proj / "Lab" / "Extra.lean").write_text(
                    "module\npublic import Lab.Base\n@[expose] public def extraVal : Nat := baseVal * 2\n"
                )
                (proj / "Lab" / "Top.lean").write_text(
                    "module\npublic import Lab.Mid\npublic import Lab.Extra\n"
                    "public theorem top_eq : midVal = 15 := rfl\n"
                    "public theorem top_extra : extraVal = 20 := rfl\n"
                )
                if arm == "lean-lsp-mcp":
                    b_res = _parse_mcp_text(cli.call_tool("lean_build", {"lean_project_path": str(proj)}))
                    d_res = _parse_mcp_text(
                        cli.call_tool("lean_diagnostic_messages", {"file_path": str(proj / "Lab" / "Top.lean")})
                    )
                    return bool(b_res.get("success")) and not any(
                        i.get("severity") == "error" for i in d_res.get("items", [])
                    )
                if arm == "upstream-beam":
                    cli.call_tool("lean_save", {"workspace": ws, "path": "Lab/Extra.lean"})
                    r_top = _parse_mcp_text(cli.call_tool("lean_refresh", {"workspace": ws, "path": "Lab/Top.lean"}))
                    return r_top.get("diagnostics", {}).get("counts", {}).get("error", 0) == 0
                r = _parse_mcp_text(
                    cli.call_tool("check", {"files": ["Lab/Extra.lean", "Lab/Top.lean"], "recheck_consumers": "transitive", "include_todos": False})
                )
                return bool(r.get("ok"))

            measure("module_split_new_file", 0, wl_module_split)
        finally:
            cli.close()
    finally:
        shutil.rmtree(proj, ignore_errors=True)
    return rows


# ---------------------------------------------------------------------------
# Part 2: End-to-End Model-in-the-Loop Benchmark across 14 Held-Out Tasks
# ---------------------------------------------------------------------------

def _apply_edits(root: Path, edits: Any) -> tuple[list[str], list[str]]:
    """Validate and apply model-generated JSON edits safely inside `root`."""
    if not isinstance(edits, list):
        return [], ["edits must be a JSON array"]
    planned: list[tuple[str, str | None]] = []
    errs: list[str] = []
    for idx, ed in enumerate(edits):
        if not isinstance(ed, dict) or not isinstance(ed.get("file"), str):
            errs.append(f"edit[{idx}]: missing file string")
            continue
        rel_raw = ed["file"]
        full = (root / rel_raw).resolve(strict=False)
        try:
            rel = full.relative_to(root.resolve()).as_posix()
        except ValueError:
            errs.append(f"edit[{idx}]: path outside workspace: {rel_raw}")
            continue
        if full.suffix != ".lean":
            errs.append(f"edit[{idx}]: non-.lean path: {rel}")
            continue
        if ed.get("delete"):
            if not full.is_file():
                errs.append(f"edit[{idx}]: cannot delete missing {rel}")
            else:
                planned.append((rel, None))
        elif isinstance(ed.get("content"), str):
            planned.append((rel, ed["content"]))
        elif isinstance(ed.get("old"), str) and isinstance(ed.get("new"), str):
            if not full.is_file():
                errs.append(f"edit[{idx}]: missing file {rel}")
                continue
            text = full.read_text(encoding="utf-8")
            cnt = text.count(ed["old"])
            if cnt != 1:
                errs.append(f"edit[{idx}]: expected 1 match in {rel}, found {cnt}")
                continue
            planned.append((rel, text.replace(ed["old"], ed["new"], 1)))
        else:
            errs.append(f"edit[{idx}]: need old+new, content, or delete")
    if errs or not planned:
        return [], errs or ["no valid edits"]
    touched: list[str] = []
    for rel, content in planned:
        full = root / rel
        if content is None:
            full.unlink(missing_ok=True)
        else:
            full.parent.mkdir(parents=True, exist_ok=True)
            full.write_text(content, encoding="utf-8")
            touched.append(rel)
    return sorted(set(touched)), []


def _snapshot_files(root: Path) -> str:
    g = WorkspaceGraph(root)
    parts = []
    for rel in sorted(g.by_path.keys()):
        txt = (root / rel).read_text(encoding="utf-8", errors="replace")
        parts.append(f"=== {rel} ===\n{txt}")
    return "\n\n".join(parts)


def _run_model_task(
    task: SuiteTask,
    arm: str,
    rep: int,
    runner: ModelRunner,
    beam_server: str,
    lsp_server: str,
    toolchain: str,
    max_rounds: int = 3,
) -> dict[str, Any]:
    proj = Path(tempfile.mkdtemp(dir="/var/tmp", prefix=f"modelbench-{arm}-{task.id}-"))
    materialize_task(task, proj, toolchain=toolchain)
    started = time.perf_counter()
    usage_total = {"input": 0, "output": 0, "thinking": 0, "cacheRead": 0, "total": 0}
    turns = 0
    mcp_calls = 0
    payload_bytes = 0
    schema_bytes = 0
    arm_error: str | None = None

    def add_usage(u: dict[str, int]) -> None:
        for k in usage_total:
            usage_total[k] += int(u.get(k, 0))

    try:
        if arm == "lean-lsp-mcp":
            cli = StdioMcpClient([lsp_server, "--lean-project-path", str(proj)], proj)
            schema_bytes = cli.schema_bytes
            try:
                feedback = ""
                for r_idx in range(max_rounds):
                    # Check current workspace via lean_build + lean_diagnostic_messages + lean_goal
                    b_res = _parse_mcp_text(cli.call_tool("lean_build", {"lean_project_path": str(proj)}))
                    diags_by_file: dict[str, Any] = {}
                    g = WorkspaceGraph(proj)
                    for rel in sorted(g.by_path.keys()):
                        d_res = _parse_mcp_text(
                            cli.call_tool("lean_diagnostic_messages", {"file_path": str(proj / rel)})
                        )
                        items = d_res.get("items", [])
                        if items:
                            diags_by_file[rel] = items[:8]
                    has_sorry = any(
                        "sorry" in (proj / rel).read_text(encoding="utf-8", errors="replace")
                        for rel in g.by_path
                    )
                    if r_idx > 0 and b_res.get("success") and not diags_by_file and not has_sorry:
                        break
                    prompt = (
                        f"Task: {task.prompt}\n\n"
                        f"Current workspace files:\n{_snapshot_files(proj)}\n\n"
                        f"lean_build success={b_res.get('success')}\n"
                        f"Diagnostics: {json.dumps(diags_by_file, ensure_ascii=False)[:3000]}\n"
                    )
                    if feedback:
                        prompt += f"\nPrevious edit errors: {feedback}\n"
                    payload, u, _, _ = runner.generate(WORKSPACE_EDIT_SYSTEM, prompt)
                    turns += 1
                    add_usage(u)
                    edits = payload.get("edits") if isinstance(payload, dict) else None
                    _, errs = _apply_edits(proj, edits)
                    feedback = "; ".join(errs)
                # Final verification check through lean-lsp-mcp
                cli.call_tool("lean_build", {"lean_project_path": str(proj)})
            finally:
                mcp_calls = cli.calls
                payload_bytes = cli.payload_bytes
                cli.close()

        elif arm == "upstream-beam":
            cli = StdioMcpClient([beam_server, "--toolset", "core"], proj)
            schema_bytes = cli.schema_bytes
            ws = {"root": str(proj)}
            try:
                feedback = ""
                for r_idx in range(max_rounds):
                    g = WorkspaceGraph(proj)
                    ordered, _ = g.topo_order(list(g.by_path.keys()))
                    diags_by_file: dict[str, Any] = {}
                    todos_by_file: dict[str, Any] = {}
                    all_clean = True
                    for rel in ordered:
                        res_raw = cli.call_tool("lean_save", {"workspace": ws, "path": rel})
                        if res_raw.get("isError"):
                            res_sync = cli.call_tool("lean_refresh", {"workspace": ws, "path": rel})
                            sc = _parse_mcp_text(res_sync)
                        else:
                            sc = _parse_mcp_text(res_raw).get("sync", {})
                        items = sc.get("diagnostics", {}).get("items", [])
                        if items or not sc.get("readiness", {}).get("save_ready"):
                            all_clean = False
                            diags_by_file[rel] = items[:8]
                        ver = sc.get("version")
                        if ver is not None:
                            td = _parse_mcp_text(
                                cli.call_tool("lean_todo", {"workspace": ws, "path": rel, "version": ver})
                            )
                            if td.get("items"):
                                all_clean = False
                                todos_by_file[rel] = td["items"][:6]
                    if r_idx > 0 and all_clean:
                        break
                    prompt = (
                        f"Task: {task.prompt}\n\n"
                        f"Current workspace files:\n{_snapshot_files(proj)}\n\n"
                        f"Diagnostics: {json.dumps(diags_by_file, ensure_ascii=False)[:3000]}\n"
                        f"Todos: {json.dumps(todos_by_file, ensure_ascii=False)[:2000]}\n"
                    )
                    if feedback:
                        prompt += f"\nPrevious edit errors: {feedback}\n"
                    payload, u, _, _ = runner.generate(WORKSPACE_EDIT_SYSTEM, prompt)
                    turns += 1
                    add_usage(u)
                    edits = payload.get("edits") if isinstance(payload, dict) else None
                    _, errs = _apply_edits(proj, edits)
                    feedback = "; ".join(errs)
            finally:
                mcp_calls = cli.calls
                payload_bytes = cli.payload_bytes
                cli.close()

        elif arm == "compact-beam":
            # Interface-only arm: same iterative edit loop, using compact workspace.py MCP server!
            cli = StdioMcpClient(
                [sys.executable, str(AGENT_DIR / "workspace.py"), str(proj), "--server", beam_server, "--allow-edits"],
                proj,
            )
            schema_bytes = cli.schema_bytes
            try:
                chk = _parse_mcp_text(
                    cli.call_tool(
                        "check",
                        {"files": list(task.focus_files), "recheck_consumers": "transitive", "include_todos": True},
                    )
                )
                feedback = ""
                for r_idx in range(max_rounds):
                    has_todos = any(
                        f.get("todos") for f in (chk.get("files", []) + chk.get("consumers", []))
                    )
                    if r_idx > 0 and chk.get("ok") and not has_todos:
                        break
                    prompt = (
                        f"Task: {task.prompt}\n\n"
                        f"Current workspace files:\n{_snapshot_files(proj)}\n\n"
                        f"Compact check result: {json.dumps(chk, ensure_ascii=False)[:3000]}\n"
                    )
                    if feedback:
                        prompt += f"\nPrevious edit errors: {feedback}\n"
                    payload, u, _, _ = runner.generate(WORKSPACE_EDIT_SYSTEM, prompt)
                    turns += 1
                    add_usage(u)
                    edits = payload.get("edits") if isinstance(payload, dict) else None
                    if isinstance(edits, list) and edits:
                        res = cli.call_tool(
                            "edit_and_check",
                            {"edits": edits, "recheck_consumers": "transitive", "include_todos": True},
                        )
                        if res.get("isError"):
                            feedback = str(res.get("content", ""))[:400]
                        else:
                            chk = _parse_mcp_text(res)
                            feedback = ""
                    else:
                        feedback = "Model did not return valid edits array"
            finally:
                mcp_calls = cli.calls
                payload_bytes = cli.payload_bytes
                cli.close()

        elif arm in ("planner-beam", "planner-upstream"):
            # Combined planner arm (or transfer control on upstream Beam for proof tasks).
            ctrl = WorkspaceController(beam_server, proj)
            direct_b = Beam(beam_server, proj) if arm == "planner-upstream" else None
            # Measure workspace schema size for planner-beam vs core schema for planner-upstream
            from workspace import CHECK_TOOL, CONTEXT_TOOL, PROBE_TOOL
            schema_bytes = len(json.dumps({"tools": [CHECK_TOOL, PROBE_TOOL, CONTEXT_TOOL]}).encode())
            try:
                if task.kind == "proof":
                    res = plan_and_prove_files(
                        ctrl,
                        list(task.focus_files),
                        runner,
                        max_repair_rounds=1,
                        direct_beam=direct_b,
                    )
                    turns = res["turns"]
                    mcp_calls = res["tool_calls"]
                    add_usage(res["usage"])
                else:
                    # Hybrid multi-file workflow:
                    # 1. Compact check/context to see structural/consumer errors + proof todos.
                    chk = ctrl.check(files=list(task.focus_files), recheck_consumers="transitive", include_todos=True)
                    mcp_calls += 1
                    # 2. One structured edit turn for structural/import/split/code fixes (and proofs).
                    feedback = ""
                    for r_idx in range(2):
                        has_todos = any(
                            f.get("todos") for f in (chk.get("files", []) + chk.get("consumers", []))
                        )
                        if r_idx > 0 and chk.get("ok") and not has_todos:
                            break
                        # If compilation errors are gone and only runnable `sorry` todos remain,
                        # hand off directly to our batched proof planner!
                        if r_idx > 0 and chk.get("ok") and has_todos:
                            todo_files = [
                                f["file"]
                                for f in (chk.get("files", []) + chk.get("consumers", []))
                                if f.get("todos")
                            ]
                            pr = plan_and_prove_files(ctrl, todo_files, runner, max_repair_rounds=1)
                            turns += pr["turns"]
                            mcp_calls += pr["tool_calls"]
                            add_usage(pr["usage"])
                            break
                        prompt = (
                            f"Task: {task.prompt}\n\n"
                            f"Current workspace files:\n{_snapshot_files(proj)}\n\n"
                            f"Compact dependency check: {json.dumps(chk, ensure_ascii=False)[:3000]}\n"
                        )
                        if feedback:
                            prompt += f"\nPrevious edit errors: {feedback}\n"
                        payload, u, _, _ = runner.generate(WORKSPACE_EDIT_SYSTEM, prompt)
                        turns += 1
                        add_usage(u)
                        edits = payload.get("edits") if isinstance(payload, dict) else None
                        touched, errs = _apply_edits(proj, edits)
                        if errs:
                            feedback = "; ".join(errs)
                            continue
                        feedback = ""
                        chk = ctrl.check(
                            files=touched or list(task.focus_files),
                            recheck_consumers="transitive",
                            include_todos=True,
                        )
                        mcp_calls += 1
                    # Final fallback: if any runnable proof todos remain, run proof planner once.
                    if chk.get("ok"):
                        todo_files = [
                            f["file"]
                            for f in (chk.get("files", []) + chk.get("consumers", []))
                            if f.get("todos")
                        ]
                        if todo_files:
                            pr = plan_and_prove_files(ctrl, todo_files, runner, max_repair_rounds=1)
                            turns += pr["turns"]
                            mcp_calls += pr["tool_calls"]
                            add_usage(pr["usage"])
            finally:
                if direct_b is not None:
                    direct_b.close()
                ctrl.close()
        else:
            raise ValueError(f"Unknown arm: {arm}")
    except Exception as exc:
        arm_error = f"{type(exc).__name__}: {exc}"

    elapsed = time.perf_counter() - started

    # Independent fresh-Lean kernel replay (always runs outside the arm!).
    t_rep = time.perf_counter()
    replay = verify_task_workspace(task, proj)
    replay_seconds = time.perf_counter() - t_rep

    shutil.rmtree(proj, ignore_errors=True)

    return {
        "bench": "model",
        "task": task.id,
        "category": task.category,
        "kind": task.kind,
        "arm": arm,
        "rep": rep,
        "model": runner.model,
        "effort": runner.effort,
        "accepted": bool(replay["ok"] and arm_error is None),
        "replay_stage": replay["stage"],
        "replay_errors": replay["errors"],
        "axioms": replay["axioms"],
        "arm_error": arm_error,
        "seconds": round(elapsed, 2),
        "replay_seconds": round(replay_seconds, 2),
        "tokens": usage_total["total"],
        "usage": usage_total,
        "model_turns": turns,
        "mcp_calls": mcp_calls,
        "payload_bytes": payload_bytes,
        "schema_bytes": schema_bytes,
    }


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=["tool", "model"], required=True)
    p.add_argument("--beam-server", default=os.environ.get("BEAM_SERVER", "lean-beam-mcp"))
    p.add_argument("--lsp-server", default=os.environ.get("LSP_SERVER", "lean-lsp-mcp"))
    p.add_argument("--toolchain", default=os.environ.get("LEAN_TOOLCHAIN", DEFAULT_TOOLCHAIN))
    p.add_argument("--backend", choices=["agy", "omp"], default="agy")
    p.add_argument("--model", default="gemini-4-hydrogen-low")
    p.add_argument("--effort", default="low")
    p.add_argument("--reps", type=int, default=1)
    p.add_argument("--arms", default="lean-lsp-mcp,upstream-beam,compact-beam,planner-beam")
    p.add_argument("--tasks", default="", help="Comma-separated subset of task IDs (default: all 14)")
    p.add_argument("--transfer-control", action="store_true", help="Also run planner-upstream on proof tasks")
    args = p.parse_args()

    if args.mode == "tool":
        all_rows: list[dict[str, Any]] = []
        orders = list(itertools.permutations(("lean-lsp-mcp", "upstream-beam", "workspace-beam")))
        n_reps = min(len(orders), max(1, args.reps))
        for rep in range(n_reps):
            for arm in orders[rep]:
                all_rows.extend(_run_tool_arm(arm, rep, args.beam_server, args.lsp_server, args.toolchain))
        # Emit summary table to stderr
        for wl in ("dep_edit_consumer_recheck", "multi_pos_tactic_probe", "module_split_new_file"):
            for cold in (True, False):
                for arm in ("lean-lsp-mcp", "upstream-beam", "workspace-beam"):
                    sub = [r for r in all_rows if r["workload"] == wl and r["arm"] == arm and r["cold"] == cold]
                    if not sub:
                        continue
                    print(
                        f"SUMMARY {wl} {'cold' if cold else 'warm'} {arm}: "
                        f"ok={sum(r['ok'] for r in sub)}/{len(sub)} "
                        f"med_ms={statistics.median(r['ms'] for r in sub):.1f} "
                        f"calls={statistics.median(r['calls'] for r in sub):.0f} "
                        f"bytes={statistics.median(r['visible_bytes'] for r in sub):.0f} "
                        f"schema={sub[0]['schema_bytes']}",
                        file=sys.stderr,
                    )
        return

    # Model benchmark mode
    selected_tasks = (
        [TASKS_BY_ID[t.strip()] for t in args.tasks.split(",") if t.strip()]
        if args.tasks
        else list(TASKS)
    )
    arms = [a.strip() for a in args.arms.split(",") if a.strip()]
    runner = ModelRunner(backend=args.backend, model=args.model, effort=args.effort)

    for rep in range(args.reps):
        for idx, task in enumerate(selected_tasks):
            # Rotate arm order deterministically per task/rep to cancel machine load drift.
            rot = (idx + rep) % len(arms)
            ordered_arms = arms[rot:] + arms[:rot]
            if args.transfer_control and task.kind == "proof" and "planner-upstream" not in ordered_arms:
                ordered_arms.append("planner-upstream")
            for arm in ordered_arms:
                rec = _run_model_task(
                    task, arm, rep, runner, args.beam_server, args.lsp_server, args.toolchain
                )
                print(json.dumps(rec, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
