"""Reusable project-aware goal/context proof planner and multi-file repair loop.

Works on arbitrary Lean 4.38 files and multi-file projects (not tied to fixed theorem names).
Supports both `agy` and `omp` headless model runners with exact provider token accounting,
and supports a `--direct` upstream-Beam transfer control to separate planner gain from
compact-interface gain.
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import time
from typing import Any

from compact import Beam, batch, closed
from workspace import WorkspaceController

FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|bv_decide|extern|set_option)\b|#(?:eval|print|check|reduce|axiom)"
)

STRATEGY_SYSTEM = """You are a Lean 4.38 proof planner. Given numbered proof obligations with live goal states, hypotheses, local definitions, and imports, output ONLY a JSON array of length N (one entry per obligation in order).
Each entry is either a short tactic/strategy string or an object:
- Simple string: "rfl", "simp", "simp_all", "omega", "decide", "grind",
  "simp [lem1, lem2]", "rw [lem1]", "cases x", "split", "induction x",
  "induction x generalizing y", "exact expr", "apply lem"
- Or object: {"kind": "induction"|"cases"|"simp"|"arith"|"rewrite"|"apply"|"custom",
  "var": "...", "generalizing": ["..."], "lemmas": ["..."], "tactic": "..."}
Never use sorry, admit, axiom, native_decide, or bv_decide. Return ONLY valid JSON, no prose."""

REPAIR_SYSTEM = """You are repairing failed Lean 4.38 proof attempts. Given each failed obligation, its goal state, previous attempt, and Lean feedback, output ONLY a JSON array of length N with revised strategies or explicit tactic scripts ({"kind":"custom","tactic":"..."}).
Never use sorry, admit, axiom, native_decide, or bv_decide. Return ONLY valid JSON, no prose."""

WORKSPACE_EDIT_SYSTEM = """You are a Lean 4.38 engineer solving a multi-file Lean task.
Output ONLY a JSON object: {"edits": [...]} where each edit is one of:
- {"file": "Rel/Path.lean", "old": "exact unique snippet", "new": "replacement"}
- {"file": "Rel/Path.lean", "content": "full file text"}  (for new files or full rewrites)
- {"file": "Rel/Path.lean", "delete": true}
Preserve all required theorem statements and signatures exactly. Never use sorry, admit, axiom, or native_decide. Return ONLY valid JSON, no prose."""


def _strip_json_fences(text: str) -> str:
    s = text.strip()
    if s.startswith("```"):
        s = re.sub(r"^```(?:json)?\s*", "", s)
        s = re.sub(r"\s*```$", "", s)
    return s.strip()


def _parse_json_payload(text: str) -> Any:
    s = _strip_json_fences(text)
    try:
        return json.loads(s)
    except json.JSONDecodeError:
        # Try extracting first top-level JSON array or object if wrapped in stray text.
        for open_c, close_c in (("[", "]"), ("{", "}")):
            i = s.find(open_c)
            j = s.rfind(close_c)
            if 0 <= i < j:
                try:
                    return json.loads(s[i : j + 1])
                except json.JSONDecodeError:
                    pass
    return None


def is_safe_tactic(tactic: str) -> bool:
    if not isinstance(tactic, str):
        return False
    s = tactic.strip()
    if not s or len(s) > 2000:
        return False
    if FORBIDDEN_RE.search(s):
        return False
    return True


def _dedup(items: list[str], limit: int = 16) -> list[str]:
    out: list[str] = []
    seen: set[str] = set()
    for x in items:
        s = x.strip()
        if s and s not in seen and is_safe_tactic(s):
            seen.add(s)
            out.append(s)
            if len(out) >= limit:
                break
    return out


def compile_strategy(
    strategy: Any,
    *,
    local_defs: list[str] | None = None,
    goal_text: str = "",
) -> list[str]:
    """Expand a reusable high-level strategy into ordered Lean 4.38 tactic candidates."""
    defs = [d for d in (local_defs or []) if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", d)]
    has_bv = bool(re.search(r"\b(?:BitVec|UInt8|UInt16|UInt32|UInt64|Int8|Int16|Int32|Int64)\b", goal_text))

    def simp_with(extra: list[str], all_hyps: bool = True) -> str:
        ls = _dedup(defs + extra, limit=12)
        head = "simp_all" if all_hyps else "simp"
        return f"{head} [{', '.join(ls)}]" if ls else head

    if isinstance(strategy, dict):
        kind = str(strategy.get("kind", "")).strip().lower()
        lemmas = [str(x).strip() for x in (strategy.get("lemmas") or []) if str(x).strip()]
        var = str(strategy.get("var", "")).strip()
        gen = [str(x).strip() for x in (strategy.get("generalizing") or []) if str(x).strip()]
        tactic = str(strategy.get("tactic") or strategy.get("term") or "").strip()

        if kind == "custom" and tactic:
            return _dedup([tactic])
        if kind == "induction" and var:
            head = f"induction {var}" + (f" generalizing {' '.join(gen)}" if gen else "")
            sa = simp_with(lemmas, all_hyps=True)
            cands = [
                f"{head} <;> {sa}",
                f"{head} <;> {sa} <;> omega",
                f"{head} <;> {sa} <;> split <;> omega",
                f"{head} <;> {sa} <;> grind",
                f"{head} <;> grind",
            ]
            if defs or lemmas:
                arith_ls = _dedup(defs + lemmas + ["Nat.succ_mul", "Nat.add_assoc"], limit=14)
                cands.insert(2, f"{head} <;> simp_all [{', '.join(arith_ls)}] <;> omega")
            if lemmas:
                cands.insert(1, f"{head} <;> simp_all [{', '.join(lemmas)}] <;> grind")
            return _dedup(cands)
        if kind == "cases":
            sa = simp_with(lemmas, all_hyps=True)
            if var:
                cands = [
                    f"cases {var} <;> {sa}",
                    f"cases {var} <;> {sa} <;> omega",
                    f"cases {var} <;> {sa} <;> grind",
                    f"cases {var} <;> grind",
                    f"split <;> {sa}",
                    f"split <;> {sa} <;> omega",
                ]
            else:
                cands = [
                    f"split <;> {sa}",
                    f"split <;> {sa} <;> omega",
                    f"split <;> grind",
                    f"by_cases _ <;> {sa}",
                ]
            return _dedup(cands)
        if kind == "arith":
            sa = simp_with(lemmas, all_hyps=True)
            cands = ["omega", f"{sa} <;> omega", f"split <;> omega", f"{sa} <;> split <;> omega"]
            if has_bv:
                cands = [
                    "simp [BitVec.and_assoc, BitVec.xor_assoc, BitVec.or_assoc]",
                    "grind",
                ] + cands
            cands.extend(["decide", "grind", f"{sa} <;> grind"])
            return _dedup(cands)
        if kind == "simp":
            cands = [
                simp_with(lemmas, all_hyps=False),
                simp_with(lemmas, all_hyps=True),
                f"{simp_with(lemmas, all_hyps=True)} <;> omega",
                f"{simp_with(lemmas, all_hyps=True)} <;> grind",
                "simp_all",
                "grind",
            ]
            return _dedup(cands)
        if kind == "rewrite":
            sa = simp_with(lemmas, all_hyps=True)
            cands = []
            if lemmas:
                joined = ", ".join(lemmas)
                cands.extend([
                    f"rw [{joined}]",
                    f"rw [{joined}] <;> simp_all",
                    f"rw [{joined}] <;> omega",
                    f"rw [{joined}] <;> grind",
                    f"simp only [{joined}]",
                    f"simpa [{joined}]",
                ])
                if len(lemmas) == 1:
                    cands.append(f"rw [← {lemmas[0]}]")
                    cands.append(f"rw [← {lemmas[0]}] <;> simp_all")
            cands.extend([sa, f"{sa} <;> grind"])
            return _dedup(cands)
        if kind == "apply" and tactic:
            return _dedup([
                f"exact {tactic}",
                f"apply {tactic}",
                f"apply {tactic} <;> assumption",
                f"apply {tactic} <;> simp_all",
                f"apply {tactic} <;> omega",
                f"apply {tactic} <;> grind",
                f"simpa using {tactic}",
            ])
        if tactic:
            return _dedup([tactic])
        return []

    if not isinstance(strategy, str):
        return []
    s = strategy.strip()
    if not is_safe_tactic(s):
        return []

    # Recognize structured string forms and expand them cleanly.
    if s in ("rfl", "trivial", "assumption", "decide"):
        return _dedup([s, "simp_all", "grind"])
    if s == "omega":
        return compile_strategy({"kind": "arith"}, local_defs=defs, goal_text=goal_text)
    if s == "bv_decide":
        return _dedup(["bv_decide", f"{simp_with([], True)} <;> bv_decide", "omega", "grind"])
    if s == "grind":
        return _dedup(["grind", f"{simp_with([], True)} <;> grind", "simp_all"])
    if s in ("simp", "simp_all"):
        return compile_strategy({"kind": "simp"}, local_defs=defs, goal_text=goal_text)
    if s == "split":
        return compile_strategy({"kind": "cases"}, local_defs=defs, goal_text=goal_text)

    m_ind = re.fullmatch(
        r"induction\s+([A-Za-z_][A-Za-z0-9_']*)"
        r"(?:\s+generalizing\s+([A-Za-z_][A-Za-z0-9_' ]*))?",
        s,
    )
    if m_ind:
        gen = m_ind.group(2).split() if m_ind.group(2) else []
        return compile_strategy(
            {"kind": "induction", "var": m_ind.group(1), "generalizing": gen},
            local_defs=defs,
            goal_text=goal_text,
        )

    m_cases = re.fullmatch(r"cases\s+([A-Za-z_][A-Za-z0-9_']*)", s)
    if m_cases:
        return compile_strategy({"kind": "cases", "var": m_cases.group(1)}, local_defs=defs, goal_text=goal_text)

    m_simp = re.fullmatch(r"(?:simp|simp_all)\s*\[([^\]]+)\]", s)
    if m_simp:
        lemmas = [x.strip() for x in m_simp.group(1).split(",") if x.strip()]
        return _dedup([s] + compile_strategy({"kind": "simp", "lemmas": lemmas}, local_defs=defs, goal_text=goal_text))

    m_rw = re.fullmatch(r"rw\s*\[([^\]]+)\]", s)
    if m_rw:
        lemmas = [x.strip() for x in m_rw.group(1).split(",") if x.strip()]
        return _dedup([s] + compile_strategy({"kind": "rewrite", "lemmas": lemmas}, local_defs=defs, goal_text=goal_text))

    # Any other valid Lean tactic string: try directly, plus fallback with grind/simp_all.
    cands = [s]
    if "<;>" not in s and "\n" not in s and ";" not in s:
        cands.extend([f"{s} <;> simp_all", f"{s} <;> omega", f"{s} <;> grind"])
    return _dedup(cands)


class ModelRunner:
    """Headless model invocation with exact provider-reported token accounting."""

    def __init__(
        self,
        backend: str = "agy",
        model: str = "gemini-4-hydrogen-low",
        effort: str = "low",
        cwd: Path | None = None,
        timeout: int = 180,
    ):
        self.backend = backend
        self.model = model
        self.effort = effort
        self.cwd = cwd or Path.cwd()
        self.timeout = timeout

    def generate(self, system_prompt: str, user_prompt: str) -> tuple[Any, dict[str, int], float, str]:
        """Returns `(parsed_json, usage_dict, elapsed_seconds, raw_text)`."""
        t0 = time.perf_counter()
        if self.backend == "agy":
            full_prompt = f"{system_prompt}\n\n{user_prompt}"
            cmd = [
                "agy",
                "--no-server",
                "--output-format",
                "json",
                "--model",
                self.model,
                "--effort",
                self.effort,
                "--disable-slash-commands",
                f"-p={full_prompt}",
            ]
            proc = subprocess.run(
                cmd,
                cwd=self.cwd,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=self.timeout,
                check=False,
            )
            elapsed = time.perf_counter() - t0
            if proc.returncode != 0:
                raise RuntimeError(f"agy failed ({proc.returncode}): {proc.stderr[:400] or proc.stdout[:400]}")
            data = json.loads(proc.stdout)
            if data.get("status") != "SUCCESS":
                raise RuntimeError(f"agy non-success status: {data.get('status')}")
            u = data.get("usage", {})
            usage = {
                "input": int(u.get("input_tokens", 0)),
                "output": int(u.get("output_tokens", 0)),
                "thinking": int(u.get("thinking_tokens", 0)),
                "cacheRead": int(u.get("cache_read_tokens", 0)),
                "total": int(u.get("total_tokens", 0)),
            }
            if usage["total"] == 0:
                usage["total"] = usage["input"] + usage["output"] + usage["cacheRead"]
            raw = data.get("response", "")
            return _parse_json_payload(raw), usage, elapsed, raw

        if self.backend == "omp":
            cmd = [
                "omp",
                "--mode",
                "json",
                "--no-tools",
                "--no-session",
                "--no-skills",
                "--no-context-files",
                "--thinking",
                self.effort,
                "--model",
                self.model,
                "--system-prompt",
                system_prompt,
                "-p",
                user_prompt,
            ]
            proc = subprocess.run(
                cmd,
                cwd=self.cwd,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=self.timeout,
                check=True,
            )
            elapsed = time.perf_counter() - t0
            events = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
            messages = [
                e["message"]
                for e in events
                if e.get("type") == "message_end"
                and e.get("message", {}).get("role") == "assistant"
            ]
            if len(messages) != 1:
                raise RuntimeError("Expected one OMP assistant event")
            msg = messages[0]
            if msg.get("stopReason") in ("error", "aborted"):
                raise RuntimeError("OMP generation failed")
            u = msg["usage"]
            usage = {
                "input": int(u.get("input", 0)),
                "output": int(u.get("output", 0)),
                "cacheRead": int(u.get("cacheRead", 0)),
                "cacheWrite": int(u.get("cacheWrite", 0)),
            }
            usage["total"] = sum(usage.values())
            raw = "".join(p["text"] for p in msg["content"] if p.get("type") == "text")
            return _parse_json_payload(raw), usage, elapsed, raw

        raise ValueError(f"Unsupported backend: {self.backend}")


def _direct_upstream_probe(beam: Beam, rel: str, line: int, col: int, tries: list[str]) -> dict[str, Any]:
    """Transfer control: probe directly via upstream lean_update + lean_run_at (no WorkspaceController)."""
    version = beam.call("update", path=rel)["version"]
    pos = dict(path=rel, version=version, line=line, character=col)

    def attempt(script: str) -> dict[str, Any]:
        return beam.call("run_at", **pos, text=script)

    if len(tries) > 1:
        combined = attempt(batch(tries))
        if closed(combined):
            for trace in reversed(combined.get("traces", [])):
                tag = trace.strip()
                if tag.startswith("compact#") and tag[8:].isdigit():
                    idx = int(tag[8:])
                    if idx < len(tries) and closed(attempt(tries[idx])):
                        return {"solved": idx}
                    break
    feedback = []
    for idx, script in enumerate(tries):
        r = attempt(script)
        if closed(r):
            return {"solved": idx}
        errors = [m["text"][:200] for m in r.get("messages", []) if m.get("severity") in ("error", "warning")]
        targets = [g["target"][:200] for g in r.get("proof_state", {}).get("goals", [])]
        feedback.append((errors or targets or ["no proof state"])[:2])
    return {"feedback": feedback}


def _apply_proof_at_line(path: Path, line_idx: int, col: int, proof: str) -> bool:
    """Replace `sorry` or `skip` at (line_idx, col) on disk, preserving indentation and statements."""
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    if line_idx < 0 or line_idx >= len(lines):
        return False
    orig = lines[line_idx]
    indent = orig[: len(orig) - len(orig.lstrip(" "))]
    rendered = proof.replace("\n", "\n" + indent)
    # Replace placeholder token starting at col (or first sorry/skip on that line).
    tail = orig[col:]
    m = re.match(r"(sorry|skip)\b", tail)
    if m:
        lines[line_idx] = orig[:col] + rendered + tail[m.end() :]
    else:
        m2 = re.search(r"\b(sorry|skip)\b", orig)
        if not m2:
            return False
        lines[line_idx] = orig[: m2.start()] + rendered + orig[m2.end() :]
    path.write_text("".join(lines), encoding="utf-8")
    return True


def _format_obligation_prompt(obligations: list[dict[str, Any]]) -> str:
    blocks = []
    for i, ob in enumerate(obligations):
        goal_lines = []
        for g in ob.get("goals", [])[:2]:
            ctx = "; ".join(g.get("context", [])[:12])
            goal_lines.append(f"  hyps: {ctx}\n  ⊢ {g.get('target', '')}")
        blocks.append(
            f"[{i}] file={ob['file']} decl={ob.get('decl', '')}\n"
            f"local_defs={ob.get('local_defs', [])}\n"
            f"snippet:\n{ob.get('snippet', '')}\n"
            + "\n".join(goal_lines)
        )
    return "\n\n".join(blocks)


def _extract_snippet_and_decl(path: Path, line_idx: int) -> tuple[str, str]:
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    start = max(0, line_idx - 8)
    end = min(len(lines), line_idx + 2)
    decl_name = ""
    for j in range(line_idx, max(-1, line_idx - 15), -1):
        m = re.search(r"\b(?:theorem|lemma|example|def)\s+([A-Za-z_][A-Za-z0-9_'.]*)", lines[j])
        if m:
            decl_name = m.group(1)
            start = max(0, j)
            break
    return "\n".join(lines[start:end]), decl_name


def _imported_local_defs(ctrl: WorkspaceController, rel: str, limit: int = 12) -> list[str]:
    """Collect qualified def/abbrev names from direct local workspace imports for cross-module bridges."""
    from workspace import _extract_decls

    names: list[str] = []
    for dep_rel in ctrl.graph.deps.get(rel, []):
        dep_info = ctrl.graph.by_path.get(dep_rel)
        dep_path = ctrl.root / dep_rel
        if not dep_info or not dep_path.is_file():
            continue
        mod = dep_info.module
        # Detect active namespace prefix if file opens one (e.g. `namespace Lab.Spec`), else module name.
        txt = dep_path.read_text(encoding="utf-8", errors="replace")
        m_ns = re.search(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", txt, flags=re.MULTILINE)
        prefix = m_ns.group(1) if m_ns else ""
        for d in _extract_decls(dep_path):
            if d["kind"] in ("def", "abbrev"):
                qname = f"{prefix}.{d['name']}" if prefix else d["name"]
                if qname not in names:
                    names.append(qname)
                    if len(names) >= limit:
                        return names
    return names


def plan_and_prove_files(
    ctrl: WorkspaceController,
    files: list[str],
    runner: ModelRunner,
    *,
    max_repair_rounds: int = 1,
    direct_beam: Beam | None = None,
) -> dict[str, Any]:
    """Discover all runnable proof obligations across `files`, plan strategies in batch,
    test via Beam backtracking + replay, repair failures with feedback, and apply winners."""
    started = time.perf_counter()
    ctx = ctrl.context(files, include_todos=True)
    obligations: list[dict[str, Any]] = []
    for fentry in ctx["files"]:
        rel = fentry["file"]
        full = ctrl.root / rel
        local_defs = [d["name"] for d in fentry["decls"] if d["kind"] in ("def", "abbrev")]
        imported_defs = _imported_local_defs(ctrl, rel)
        all_defs = list(dict.fromkeys(local_defs + imported_defs))
        for td in fentry.get("todos", []):
            if not td.get("runnable") or not td.get("goals"):
                continue
            if td["kind"] not in ("sorry", "incomplete_proof", "hole", "error"):
                continue
            snippet, decl_name = _extract_snippet_and_decl(full, td["line"])
            obligations.append(
                {
                    "file": rel,
                    "line": td["line"],
                    "col": td["col"],
                    "kind": td["kind"],
                    "goals": td["goals"],
                    "local_defs": all_defs,
                    "decl": decl_name,
                    "snippet": snippet,
                    "solved": False,
                    "proof": None,
                    "strategy": None,
                    "feedback": None,
                }
            )

    usage_total = {"input": 0, "output": 0, "thinking": 0, "cacheRead": 0, "total": 0}
    turns = 0
    tool_calls = 0

    def add_usage(u: dict[str, int]) -> None:
        for k in usage_total:
            usage_total[k] += int(u.get(k, 0))

    if not obligations:
        return {
            "obligations": [],
            "solved": 0,
            "total": 0,
            "turns": 0,
            "tool_calls": 0,
            "usage": usage_total,
            "seconds": time.perf_counter() - started,
        }

    # Turn 1: batched strategy selection for all obligations.
    plans, u1, _, _ = runner.generate(STRATEGY_SYSTEM, _format_obligation_prompt(obligations))
    turns += 1
    add_usage(u1)
    if not isinstance(plans, list) or len(plans) != len(obligations):
        plans = [None] * len(obligations)

    def probe_obligation(ob: dict[str, Any], candidates: list[str]) -> dict[str, Any]:
        nonlocal tool_calls
        if not candidates:
            return {"feedback": [["no valid candidates compiled"]]}
        tool_calls += 1
        if direct_beam is not None:
            return _direct_upstream_probe(direct_beam, ob["file"], ob["line"], ob["col"], candidates)
        return ctrl.probe(file=ob["file"], line=ob["line"], column=ob["col"], tries=candidates)

    for ob, strat in zip(obligations, plans):
        goal_text = " ".join(g.get("target", "") + " " + " ".join(g.get("context", [])) for g in ob["goals"])
        cands = compile_strategy(strat, local_defs=ob["local_defs"], goal_text=goal_text)
        ob["strategy"] = strat
        res = probe_obligation(ob, cands)
        if "solved" in res:
            ob["solved"] = True
            ob["proof"] = cands[res["solved"]]
        else:
            ob["feedback"] = res.get("feedback") or res.get("dep_errors")

    # Targeted repair rounds for remaining unsolved obligations.
    for _ in range(max_repair_rounds):
        unsolved = [ob for ob in obligations if not ob["solved"]]
        if not unsolved:
            break
        blocks = []
        for idx, ob in enumerate(unsolved):
            blocks.append(
                f"[{idx}] file={ob['file']} decl={ob['decl']}\n"
                f"snippet:\n{ob['snippet']}\n"
                f"goals={json.dumps(ob['goals'][:2], ensure_ascii=False)}\n"
                f"prev_strategy={json.dumps(ob['strategy'], ensure_ascii=False)}\n"
                f"feedback={json.dumps((ob['feedback'] or [])[:4], ensure_ascii=False)}"
            )
        revisions, ur, _, _ = runner.generate(REPAIR_SYSTEM, "\n\n".join(blocks))
        turns += 1
        add_usage(ur)
        if not isinstance(revisions, list) or len(revisions) != len(unsolved):
            continue
        for ob, rev in zip(unsolved, revisions):
            goal_text = " ".join(g.get("target", "") + " " + " ".join(g.get("context", [])) for g in ob["goals"])
            cands = compile_strategy(rev, local_defs=ob["local_defs"], goal_text=goal_text)
            res = probe_obligation(ob, cands)
            if "solved" in res:
                ob["solved"] = True
                ob["proof"] = cands[res["solved"]]
                ob["strategy"] = rev
            else:
                ob["feedback"] = res.get("feedback") or res.get("dep_errors")

    # Apply solved proofs from bottom to top per file so line numbers never shift.
    by_file: dict[str, list[dict[str, Any]]] = {}
    for ob in obligations:
        if ob["solved"] and ob["proof"]:
            by_file.setdefault(ob["file"], []).append(ob)
    touched_files: list[str] = []
    for rel, obs in by_file.items():
        obs.sort(key=lambda x: (x["line"], x["col"]), reverse=True)
        full = ctrl.root / rel
        changed = False
        for ob in obs:
            if _apply_proof_at_line(full, ob["line"], ob["col"], ob["proof"]):
                changed = True
        if changed:
            touched_files.append(rel)

    check_res = None
    if touched_files:
        tool_calls += 1
        check_res = ctrl.check(files=touched_files, recheck_consumers="transitive", include_todos=True)

    return {
        "obligations": [
            {
                "file": ob["file"],
                "decl": ob["decl"],
                "line": ob["line"],
                "solved": ob["solved"],
                "proof": ob["proof"],
                "strategy": ob["strategy"],
            }
            for ob in obligations
        ],
        "solved": sum(1 for ob in obligations if ob["solved"]),
        "total": len(obligations),
        "check_ok": bool(check_res["ok"]) if check_res is not None else False,
        "turns": turns,
        "tool_calls": tool_calls,
        "usage": usage_total,
        "seconds": time.perf_counter() - started,
    }
