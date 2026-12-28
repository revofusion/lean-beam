"""Compact dependency-aware multi-file Beam workspace controller and MCP server.

Keeps one Beam core session open for a Lean 4.38 workspace and provides:
  - `check`: topological dependency checkpointing (`lean_save`) + consumer refresh
    (`lean_refresh`) + compact diagnostics & actionable todos/goals.
  - `probe`: dependency-aware single or multi-position batched tactic probing (`first` + replay)
    or goal inspection.
  - `context`: compact module import/consumer graph, declaration headers, and open todos/goals.
  - `edit_and_check` (opt-in via `--allow-edits`): validated multi-file edits + immediate `check`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Any

from compact import Beam, batch, closed, goals as compact_goals
from depgraph import WorkspaceGraph

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|partial|unsafe|meta)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)"
)

CHECK_TOOL = dict(
    name="check",
    description=(
        "Dependency-aware check of Lean files and their consumers. Saves edited/unbuilt "
        "local dependencies in topological order via Beam zero-build checkpoints, refreshes "
        "affected consumers, handles lakefile/deleted-module invalidation, and returns "
        "compact diagnostics and open goals/todos."
    ),
    inputSchema=dict(
        type="object",
        additionalProperties=False,
        properties=dict(
            files=dict(
                type="array",
                items=dict(type="string", minLength=1),
                description="Relative .lean paths to check. Omit to check all changed files.",
            ),
            recheck_consumers=dict(
                type="string",
                enum=["none", "direct", "transitive"],
                description="Consumer recheck scope after dependency saves (default transitive).",
            ),
            save=dict(
                oneOf=[
                    dict(type="boolean"),
                    dict(type="string", enum=["deps", "all", "none"]),
                ],
                description=(
                    "Checkpoint policy: 'deps' (default: zero-build save modules with downstream "
                    "consumers, fast sync/refresh leaves; lazily checkpointed if imported later), "
                    "'all'/true (save every checked module), or 'none'/false."
                ),
            ),
            include_todos=dict(
                type="boolean",
                description="Include open sorries/holes/incomplete-proof goals (default true).",
            ),
            diagnostics=dict(
                type="string",
                enum=["errors", "all"],
                description="Diagnostic filter: errors (default) or all.",
            ),
        ),
    ),
)

PROBE_ITEM_SCHEMA = dict(
    type="object",
    required=["file", "line", "column"],
    additionalProperties=False,
    properties=dict(
        file=dict(type="string", minLength=1),
        line=dict(type="integer", minimum=0),
        column=dict(type="integer", minimum=0),
        tries=dict(
            type="array",
            maxItems=32,
            items=dict(type="string", minLength=1),
        ),
        mode=dict(type="string", enum=["tactic", "command"]),
        profile=dict(type="boolean"),
    ),
)

PROBE_TOOL = dict(
    name="probe",
    description=(
        "Speculative Lean tactic or command probe, goal inspection, or elaboration profiling "
        "(single position or batch `probes`). Set mode='command' for top-level #check/#print or "
        "whole-declaration replacement, and profile=true to compare elaboration/kernel elapsed_ms "
        "and phase spans without disk edits or cold lake builds. Automatically checkpoints dirty "
        "local dependencies and refreshes stale imports first."
    ),
    inputSchema=dict(
        type="object",
        additionalProperties=False,
        properties=dict(
            file=dict(type="string", minLength=1),
            line=dict(type="integer", minimum=0),
            column=dict(type="integer", minimum=0),
            tries=dict(
                type="array",
                maxItems=32,
                items=dict(type="string", minLength=1),
            ),
            mode=dict(type="string", enum=["tactic", "command"]),
            profile=dict(type="boolean"),
            probes=dict(
                type="array",
                minItems=1,
                maxItems=32,
                items=PROBE_ITEM_SCHEMA,
            ),
        ),
    ),
)

CONTEXT_TOOL = dict(
    name="context",
    description=(
        "Compact workspace context for one or more Lean files: local imports, direct and "
        "transitive consumers, declaration signatures, open goals/todos, and source excerpts "
        "around diagnostics/todos (collapses repeated file reads and greps)."
    ),
    inputSchema=dict(
        type="object",
        additionalProperties=False,
        properties=dict(
            files=dict(
                type="array",
                items=dict(type="string", minLength=1),
                description="Relative .lean paths. Omit for workspace graph overview.",
            ),
            include_todos=dict(
                type="boolean",
                description="Sync/check files and include live todos/goals (default true).",
            ),
            excerpt_radius=dict(
                type="integer",
                minimum=0,
                maximum=30,
                description="Source lines around each error/todo to include (default 4; 0 omits).",
            ),
        ),
    ),
)

EDIT_AND_CHECK_TOOL = dict(
    name="edit_and_check",
    description=(
        "Apply validated edits (replace old->new, write full content, or delete) to .lean files "
        "inside the workspace, then run dependency-aware `check` with consumer recheck."
    ),
    inputSchema=dict(
        type="object",
        required=["edits"],
        additionalProperties=False,
        properties=dict(
            edits=dict(
                type="array",
                minItems=1,
                items=dict(
                    type="object",
                    required=["file"],
                    additionalProperties=False,
                    properties=dict(
                        file=dict(type="string", minLength=1),
                        old=dict(type="string"),
                        new=dict(type="string"),
                        content=dict(type="string"),
                        delete=dict(type="boolean"),
                    ),
                ),
            ),
            recheck_consumers=dict(type="string", enum=["none", "direct", "transitive"]),
            save=dict(
                oneOf=[
                    dict(type="boolean"),
                    dict(type="string", enum=["deps", "all", "none"]),
                ]
            ),
            include_todos=dict(type="boolean"),
            diagnostics=dict(type="string", enum=["errors", "all"]),
        ),
    ),
)


class BeamCallError(RuntimeError):
    """Structured error decoded from a Beam MCP tool error response."""

    def __init__(self, code: str, message: str, data: dict[str, Any] | None = None):
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message
        self.data = data or {}


DIAG_KIND_PATTERNS = (
    ("timeout", re.compile(r"deterministic timeout|maxHeartbeats|maxRecDepth|timeout", re.I)),
    ("visibility", re.compile(r"imported privately|@\[expose\]|unknown module|object file .* does not exist", re.I)),
    ("guard", re.compile(r"#guard|guard_msgs", re.I)),
    ("defeq", re.compile(r"not a definitional equality|definitional equality", re.I)),
    ("type_mismatch", re.compile(r"type mismatch|application type mismatch", re.I)),
    ("unsolved_goals", re.compile(r"unsolved goals", re.I)),
    ("unknown_id", re.compile(r"unknown identifier|unknown constant|unknown namespace", re.I)),
    ("tactic", re.compile(r"tactic '[^']+' failed|omega could not prove|simp made no progress", re.I)),
    ("syntax", re.compile(r"expected token|unexpected token|unexpected identifier|invalid syntax", re.I)),
)


def _classify_diag(msg: str) -> str:
    for kind, pat in DIAG_KIND_PATTERNS:
        if pat.search(msg):
            return kind
    return "other"


def _compact_profile(prof: dict[str, Any] | None) -> dict[str, Any] | None:
    if not isinstance(prof, dict):
        return None
    summary = prof.get("summary") or {}
    out: dict[str, Any] = {"elapsed_ms": prof.get("elapsed_ms")}
    phases = [
        {"category": s.get("category"), "ms": s.get("duration_ms")}
        for s in summary.get("phase_spans", [])
    ]
    if phases:
        out["phases"] = phases
    top = [
        {
            "category": s.get("category"),
            "ms": s.get("duration_ms"),
            **({"label": s["label"][:100]} if s.get("label") else {}),
        }
        for s in summary.get("top_spans", [])[:5]
    ]
    if top:
        out["top"] = top
    if prof.get("truncated"):
        out["truncated"] = True
    return out


def _compact_diag(item: dict[str, Any]) -> dict[str, Any]:
    rng = item.get("range", {})
    start = rng.get("start", {})
    msg = item.get("message", "")[:400]
    out: dict[str, Any] = {
        "line": start.get("line", 0),
        "col": start.get("character", 0),
        "sev": item.get("severity", "error"),
        "kind": _classify_diag(msg),
        "msg": msg,
    }
    if item.get("save_blocking"):
        out["blocking"] = True
    return out


def _extract_excerpts(path: Path, focus_lines: list[int], radius: int) -> list[dict[str, Any]]:
    if radius <= 0 or not focus_lines:
        return []
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    if not lines:
        return []
    ranges: list[list[int]] = []
    for ln in sorted(set(focus_lines)):
        lo = max(0, ln - radius)
        hi = min(len(lines) - 1, ln + radius)
        if ranges and lo <= ranges[-1][1] + 1:
            ranges[-1][1] = max(ranges[-1][1], hi)
        else:
            ranges.append([lo, hi])
    out = []
    for lo, hi in ranges[:8]:
        out.append(
            {
                "start_line": lo,
                "end_line": hi,
                "text": "\n".join(f"{i}: {lines[i]}" for i in range(lo, hi + 1)),
            }
        )
    return out


def _compact_todo(item: dict[str, Any]) -> dict[str, Any]:
    out: dict[str, Any] = {"kind": item.get("kind", "unknown")}
    pos = item.get("run_at_position") or item.get("range", {}).get("start")
    if pos:
        out["line"] = pos.get("line", 0)
        out["col"] = pos.get("character", 0)
    if "run_at_position" in item:
        out["runnable"] = True
    if item.get("message"):
        out["msg"] = item["message"][:300]
    ps = item.get("proof_state") or {}
    if ps.get("goals"):
        out["goals"] = compact_goals(ps["goals"])
    return out


def _extract_decls(path: Path) -> list[dict[str, Any]]:
    decls: list[dict[str, Any]] = []
    for idx, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines()):
        m = DECL_RE.match(line)
        if m:
            decls.append({"line": idx, "kind": m.group(1), "name": m.group(2), "sig": line.strip()[:160]})
    return decls


class WorkspaceController:
    """Dependency-aware, cache-correct wrapper around a persistent Beam core MCP session."""

    def __init__(self, server_cmd: str | list[str], root: Path | str):
        self.root = Path(root).resolve(strict=True)
        self.beam = Beam(server_cmd, self.root)
        self.graph = WorkspaceGraph(self.root)
        self.dep_epoch: dict[str, int] = {}
        self.saved_hashes: dict[str, str] = {}
        self.synced_dep_epochs: dict[str, dict[str, int]] = {}
        self.open_docs: set[str] = set()
        self.doc_versions: dict[str, int] = {}

    def close(self) -> None:
        self.beam.close()

    def _beam_call(self, method: str, **args: Any) -> dict[str, Any]:
        args["workspace"] = {"root": str(self.root)}
        self.beam.sequence += 1
        seq = self.beam.sequence
        self.beam.send(dict(id=seq, method="tools/call", params=dict(name="lean_" + method, arguments=args)))
        for line in self.beam.proc.stdout:
            r = json.loads(line)
            if r.get("id") != seq:
                continue
            if "error" in r:
                raise BeamCallError("rpcError", str(r["error"]))
            result = r["result"]
            if result.get("isError"):
                sc = result.get("structuredContent")
                if isinstance(sc, dict) and "code" in sc:
                    raise BeamCallError(sc["code"], sc.get("message", ""), sc.get("data"))
                content = result.get("content", [])
                if content and isinstance(content[0], dict) and isinstance(content[0].get("text"), str):
                    try:
                        parsed = json.loads(content[0]["text"])
                        if isinstance(parsed, dict) and "code" in parsed:
                            raise BeamCallError(
                                parsed["code"], parsed.get("message", ""), parsed.get("data")
                            )
                    except json.JSONDecodeError:
                        pass
                raise BeamCallError("toolError", str(content))
            return result["structuredContent"]
        raise BeamCallError("beamExited", "Beam server exited unexpectedly")

    def _validate_rel_lean(self, file_path: str, must_exist: bool = True) -> str:
        rel = self.graph.normalize_path(file_path)
        full = self.root / rel
        if full.suffix != ".lean":
            raise ValueError(f"expected .lean file: {file_path}")
        if must_exist and not full.is_file():
            raise FileNotFoundError(f"missing .lean file: {rel}")
        return rel

    def _bump_epoch(self, rel: str) -> None:
        self.dep_epoch[rel] = self.dep_epoch.get(rel, 0) + 1

    def _dep_snapshot(self, rel: str) -> dict[str, int]:
        deps = self.graph.local_deps_closure([rel])
        return {d: self.dep_epoch.get(d, 0) for d in deps}

    def _needs_refresh(self, rel: str) -> bool:
        if rel not in self.open_docs:
            return False
        prev = self.synced_dep_epochs.get(rel)
        if prev is None:
            return True
        return prev != self._dep_snapshot(rel)

    def _handle_workspace_changes(self) -> dict[str, Any]:
        changes = self.graph.refresh()
        invalidations: list[str] = []
        if changes["config_changed"]:
            try:
                self._beam_call("drop_workspace")
            except BeamCallError:
                pass
            self.dep_epoch.clear()
            self.saved_hashes.clear()
            self.synced_dep_epochs.clear()
            self.open_docs.clear()
            self.doc_versions.clear()
            invalidations.append("drop_workspace:config_changed")
        for deleted in changes["deleted"]:
            try:
                self._beam_call("close", path=deleted)
            except BeamCallError:
                pass
            self.open_docs.discard(deleted)
            self.doc_versions.pop(deleted, None)
            self.saved_hashes.pop(deleted, None)
            self.synced_dep_epochs.pop(deleted, None)
            for art in self.graph.stale_artifact_paths(deleted):
                art.unlink(missing_ok=True)
            self._bump_epoch(deleted)
            invalidations.append(f"deleted:{deleted}")
        changes["invalidations"] = invalidations
        return changes

    def _sync_or_refresh(self, rel: str, *, force_refresh: bool = False, diagnostics: str = "errors") -> dict[str, Any]:
        use_refresh = force_refresh or self._needs_refresh(rel)
        method = "refresh" if (use_refresh and rel in self.open_docs) else "sync"
        try:
            res = self._beam_call(method, path=rel, diagnostics=diagnostics)
        except BeamCallError as e:
            if e.code in ("syncBarrierIncomplete", "workerExited", "workerCrashed"):
                # Save any stale deps named by Beam, then refresh once.
                for dep_path in e.data.get("save_deps", []):
                    try:
                        dep_rel = self._validate_rel_lean(dep_path)
                        self._checkpoint(dep_rel, diagnostics="errors")
                    except (ValueError, FileNotFoundError, BeamCallError):
                        pass
                try:
                    res = self._beam_call("refresh", path=rel, diagnostics=diagnostics)
                except BeamCallError as e2:
                    if e2.code == "syncBarrierIncomplete":
                        # Fatal import / header error: surface completion-blocking diagnostics cleanly.
                        blockers = e2.data.get("completion_blocking_diagnostics") or []
                        if not blockers:
                            blockers = [
                                {
                                    "range": {"start": {"line": 0, "character": 0}},
                                    "severity": "error",
                                    "message": e2.message,
                                    "save_blocking": True,
                                }
                            ]
                        return {
                            "readiness": {
                                "save_ready": False,
                                "reason": "syncBarrierIncomplete",
                                "blocking_error_count": len(blockers),
                                "blocking_messages": [e2.message[:300]],
                            },
                            "diagnostics": {
                                "counts": {"error": len(blockers), "warning": 0},
                                "items": blockers,
                            },
                        }
                    raise
            else:
                raise
        self.open_docs.add(rel)
        if "version" in res:
            self.doc_versions[rel] = res["version"]
        self.synced_dep_epochs[rel] = self._dep_snapshot(rel)
        return res

    def _checkpoint(
        self,
        rel: str,
        *,
        force_refresh: bool = False,
        diagnostics: str = "errors",
    ) -> tuple[bool, dict[str, Any], str | None]:
        """Attempt `lean_save`, returning `(saved_ok, sync_verdict, note)`."""
        info = self.graph.by_path[rel]
        # Only refresh before save if the document is already open in Beam (stale worker imports).
        # Unopened files load fresh imports directly inside `lean_save`.
        if rel in self.open_docs and (force_refresh or self._needs_refresh(rel)):
            sync_res = self._sync_or_refresh(rel, force_refresh=True, diagnostics=diagnostics)
            if not sync_res.get("readiness", {}).get("save_ready"):
                return False, sync_res, "not_save_ready"
        try:
            save_res = self._beam_call("save", path=rel, diagnostics=diagnostics)
            self.open_docs.add(rel)
            sync_res = save_res.get("sync", {})
            if "version" in sync_res:
                self.doc_versions[rel] = sync_res["version"]
            self.saved_hashes[rel] = info.content_hash
            self._bump_epoch(rel)
            self.synced_dep_epochs[rel] = self._dep_snapshot(rel)
            return True, sync_res, None
        except BeamCallError as e:
            if e.code == "saveImportsChanged":
                self._sync_or_refresh(rel, force_refresh=True, diagnostics=diagnostics)
                try:
                    save_res = self._beam_call("save", path=rel, diagnostics=diagnostics)
                    self.open_docs.add(rel)
                    sync_res = save_res.get("sync", {})
                    if "version" in sync_res:
                        self.doc_versions[rel] = sync_res["version"]
                    self.saved_hashes[rel] = info.content_hash
                    self._bump_epoch(rel)
                    self.synced_dep_epochs[rel] = self._dep_snapshot(rel)
                    return True, sync_res, "recovered_saveImportsChanged"
                except BeamCallError as e2:
                    sync_res = e2.data.get("sync") or self._sync_or_refresh(
                        rel, force_refresh=True, diagnostics=diagnostics
                    )
                    return False, sync_res, e2.code
            if e.code == "syncBarrierIncomplete":
                for dep_path in e.data.get("save_deps", []):
                    try:
                        dep_rel = self._validate_rel_lean(dep_path)
                        self._checkpoint(dep_rel, diagnostics="errors")
                    except (ValueError, FileNotFoundError, BeamCallError):
                        pass
                sync_res = self._sync_or_refresh(rel, force_refresh=True, diagnostics=diagnostics)
                if sync_res.get("readiness", {}).get("save_ready"):
                    return self._checkpoint(rel, force_refresh=False, diagnostics=diagnostics)
                return False, sync_res, e.code
            if (
                e.code in ("saveUnsupportedSetup", "saveDocumentErrors", "documentErrors")
                or (e.code == "invalidParams" and (e.data.get("sync") or "cannot save artifacts" in e.message))
            ):
                sync_res = e.data.get("sync") or self._sync_or_refresh(rel, diagnostics=diagnostics)
                self.open_docs.add(rel)
                if "version" in sync_res:
                    self.doc_versions[rel] = sync_res["version"]
                self.synced_dep_epochs[rel] = self._dep_snapshot(rel)
                return False, sync_res, "documentErrors" if e.code == "invalidParams" else e.code
            raise

    def _collect_todos(self, rel: str, version: int) -> list[dict[str, Any]]:
        try:
            res = self._beam_call("todo", path=rel, version=version)
            return [_compact_todo(item) for item in res.get("items", [])]
        except BeamCallError:
            return []

    def _format_file_result(
        self,
        rel: str,
        sync_res: dict[str, Any],
        *,
        saved: bool,
        include_todos: bool,
        note: str | None = None,
    ) -> dict[str, Any]:
        readiness = sync_res.get("readiness", {})
        diag = sync_res.get("diagnostics", {})
        counts = diag.get("counts", {})
        items = [_compact_diag(i) for i in diag.get("items", [])]
        blocking = readiness.get("blocking_error_count", 0)
        err_count = counts.get("error", 0)
        ok = (blocking == 0 and err_count == 0)
        out: dict[str, Any] = {
            "file": rel,
            "ok": ok,
            "saved": saved,
            "errors": items,
        }
        if counts.get("warning", 0):
            out["warnings"] = counts["warning"]
        if readiness.get("blocking_messages"):
            out["blocking_messages"] = readiness["blocking_messages"]
        if note and note != "not_save_ready":
            out["note"] = note
        if include_todos and ("version" in sync_res):
            todos = self._collect_todos(rel, sync_res["version"])
            if todos:
                out["todos"] = todos
        return out

    def ensure_deps_ready(self, files: list[str]) -> tuple[list[str], list[dict[str, Any]]]:
        """Ensure all local dependencies of `files` have up-to-date checkpoints."""
        deps = self.graph.local_deps_closure(files)
        failed: list[dict[str, Any]] = []
        failed_set: set[str] = set()
        saved_deps: list[str] = []
        for dep in deps:
            if any(d in failed_set for d in self.graph.deps.get(dep, [])):
                failed_set.add(dep)
                continue
            info = self.graph.by_path[dep]
            needs_save = (
                self.saved_hashes.get(dep) != info.content_hash
                or not self.graph.has_olean(dep)
                or self._needs_refresh(dep)
            )
            if not needs_save:
                continue
            ok, sync_res, note = self._checkpoint(dep, force_refresh=self._needs_refresh(dep))
            if ok:
                saved_deps.append(dep)
            else:
                failed_set.add(dep)
                failed.append(self._format_file_result(dep, sync_res, saved=False, include_todos=True, note=note))
        return saved_deps, failed

    def check(
        self,
        files: list[str] | None = None,
        *,
        recheck_consumers: str = "transitive",
        save: str | bool = "deps",
        include_todos: bool = True,
        diagnostics: str = "errors",
    ) -> dict[str, Any]:
        if recheck_consumers not in ("none", "direct", "transitive"):
            raise ValueError("recheck_consumers must be none, direct, or transitive")
        if diagnostics not in ("errors", "all"):
            raise ValueError("diagnostics must be errors or all")
        if save is True:
            save_mode = "all"
        elif save is False:
            save_mode = "none"
        elif save in ("deps", "all", "none"):
            save_mode = save
        else:
            raise ValueError("save must be 'deps', 'all', 'none', or bool")

        changes = self._handle_workspace_changes()
        if files is None:
            targets = sorted(
                set(changes["added"]) | set(changes["modified"]) | set(changes["deleted_consumers"])
            )
            if not targets:
                targets = sorted(self.graph.by_path.keys())
        else:
            targets = [self._validate_rel_lean(f, must_exist=True) for f in files]
            for dc in changes["deleted_consumers"]:
                if dc not in targets and dc in self.graph.by_path:
                    targets.append(dc)

        targets_ordered, cycles = self.graph.topo_order(targets)
        if cycles:
            return {
                "ok": False,
                "error": "import_cycle",
                "cycles": cycles,
                "files": [],
                "consumers": [],
                "skipped_consumers": [],
            }

        saved_deps, dep_failures = self.ensure_deps_ready(targets_ordered)
        failed_files: set[str] = {f["file"] for f in dep_failures}
        file_results: list[dict[str, Any]] = list(dep_failures)
        checked_set: set[str] = set(failed_files)
        saved_targets: list[str] = []

        # Determine consumers ahead of time so we know which targets have downstream readers.
        if recheck_consumers == "none":
            consumers: list[str] = []
        elif recheck_consumers == "direct":
            consumers = self.graph.direct_consumers(targets_ordered)
        else:
            consumers = self.graph.transitive_consumers(targets_ordered)
        consumer_set = set(consumers)

        for rel in targets_ordered:
            if any(d in failed_files for d in self.graph.deps.get(rel, [])):
                failed_files.add(rel)
                file_results.append({"file": rel, "ok": False, "saved": False, "skipped_due_to_dep": True})
                continue
            has_downstream = bool(set(self.graph.consumers.get(rel, [])) & (set(targets_ordered) | consumer_set))
            should_save = (save_mode == "all") or (save_mode == "deps" and has_downstream) or has_downstream
            if should_save:
                saved_ok, sync_res, note = self._checkpoint(
                    rel, force_refresh=self._needs_refresh(rel), diagnostics=diagnostics
                )
            else:
                sync_res = self._sync_or_refresh(
                    rel, force_refresh=self._needs_refresh(rel), diagnostics=diagnostics
                )
                saved_ok, note = False, None
            rec = self._format_file_result(
                rel, sync_res, saved=saved_ok, include_todos=include_todos, note=note
            )
            file_results.append(rec)
            checked_set.add(rel)
            if not rec["ok"]:
                failed_files.add(rel)
            elif saved_ok:
                saved_targets.append(rel)

        consumer_results: list[dict[str, Any]] = []
        skipped_consumers: list[str] = []
        for cons in consumers:
            if any(d in failed_files for d in self.graph.deps.get(cons, [])):
                failed_files.add(cons)
                skipped_consumers.append(cons)
                continue
            has_deeper = any(c in consumer_set for c in self.graph.consumers.get(cons, []))
            if (save_mode == "all") or (has_deeper and save_mode != "none"):
                saved_ok, sync_res, note = self._checkpoint(
                    cons, force_refresh=True, diagnostics=diagnostics
                )
            else:
                sync_res = self._sync_or_refresh(cons, force_refresh=True, diagnostics=diagnostics)
                saved_ok, note = False, None
            rec = self._format_file_result(
                cons, sync_res, saved=saved_ok, include_todos=include_todos, note=note
            )
            consumer_results.append(rec)
            if not rec["ok"]:
                failed_files.add(cons)

        all_ok = not failed_files and all(r["ok"] for r in file_results) and all(r["ok"] for r in consumer_results)
        out: dict[str, Any] = {
            "ok": all_ok,
            "files": file_results,
            "consumers": consumer_results,
        }
        if skipped_consumers:
            out["skipped_consumers"] = skipped_consumers
        if saved_deps:
            out["deps_checkpointed"] = saved_deps
        if changes["invalidations"]:
            out["invalidations"] = changes["invalidations"]
        return out

    def _probe_one(
        self,
        file: str,
        line: int,
        column: int,
        tries: list[str] | None = None,
        *,
        mode: str = "tactic",
        profile: bool = False,
    ) -> dict[str, Any]:
        if any(type(n) is not int or n < 0 for n in (line, column)):
            raise ValueError("invalid position")
        if mode not in ("tactic", "command"):
            raise ValueError("mode must be tactic or command")
        rel = self._validate_rel_lean(file, must_exist=True)
        if tries is None:
            tries = []
        if not isinstance(tries, list) or len(tries) > 32 or any(
            not isinstance(t, str) or not t.strip() for t in tries
        ):
            raise ValueError("expected up to 32 nonempty tactic/command strings")

        # Ensure upstream local deps are checkpointed and this file sees fresh imports.
        _, dep_failures = self.ensure_deps_ready([rel])
        if dep_failures:
            return {"dep_errors": dep_failures}
        if self._needs_refresh(rel):
            sync_res = self._sync_or_refresh(rel, force_refresh=True)
            version = sync_res["version"]
        else:
            upd = self._beam_call("update", path=rel)
            version = upd["version"]
            self.open_docs.add(rel)
            self.doc_versions[rel] = version
            self.synced_dep_epochs[rel] = self._dep_snapshot(rel)

        full = self.root / rel
        source = full.read_bytes()
        pos = dict(path=rel, version=version, line=line, character=column)

        def attempt(script: str, use_profile: bool = False) -> dict[str, Any]:
            extra = {"profile": True} if use_profile else {}
            return self._beam_call("run_at", **pos, text=script, **extra)

        def finalize(val: dict[str, Any]) -> dict[str, Any]:
            if full.read_bytes() != source:
                raise RuntimeError("file changed during probe, retry")
            return val

        if not tries:
            g = self._beam_call("goals", **pos, mode="before")
            return finalize({"goals": compact_goals(g.get("goals", []))})

        # Command-level speculative probe (e.g. #check, #print, or whole-declaration profiling).
        if mode == "command":
            runs = []
            for idx, script in enumerate(tries):
                r = attempt(script, use_profile=profile)
                msgs = [
                    {"sev": m.get("severity", "info"), "text": m.get("text", "")[:300]}
                    for m in r.get("messages", [])
                ]
                has_err = any(m["sev"] == "error" for m in msgs)
                entry: dict[str, Any] = {
                    "idx": idx,
                    "ok": bool(r.get("success")) and not has_err,
                }
                if msgs:
                    entry["messages"] = msgs[:4]
                prof = _compact_profile(r.get("profile"))
                if prof is not None:
                    entry["profile"] = prof
                runs.append(entry)
            out: dict[str, Any] = {"runs": runs}
            if profile:
                ok_runs = [r for r in runs if r["ok"] and "profile" in r and r["profile"].get("elapsed_ms") is not None]
                if ok_runs:
                    best = min(ok_runs, key=lambda r: r["profile"]["elapsed_ms"])
                    out["fastest_ok"] = best["idx"]
            return finalize(out)

        if len(tries) > 1 and not profile:
            combined = attempt(batch(tries), use_profile=False)
            if closed(combined):
                for trace in reversed(combined.get("traces", [])):
                    tag = trace.strip()
                    if tag.startswith("compact#") and tag[8:].isdigit():
                        idx = int(tag[8:])
                        if idx < len(tries):
                            rep = attempt(tries[idx], use_profile=False)
                            if closed(rep):
                                return finalize({"solved": idx})
                        break

        if profile:
            runs = []
            for idx, script in enumerate(tries):
                r = attempt(script, use_profile=True)
                ok = closed(r)
                entry = {"idx": idx, "ok": ok}
                prof = _compact_profile(r.get("profile"))
                if prof is not None:
                    entry["profile"] = prof
                if not ok:
                    errs = [m["text"][:200] for m in r.get("messages", []) if m.get("severity") in ("error", "warning")]
                    targets = [g["target"][:200] for g in r.get("proof_state", {}).get("goals", [])]
                    entry["feedback"] = (errs or targets or ["no proof state"])[:2]
                runs.append(entry)
            ok_runs = [r for r in runs if r["ok"] and "profile" in r and r["profile"].get("elapsed_ms") is not None]
            out = {"runs": runs}
            if ok_runs:
                best = min(ok_runs, key=lambda r: r["profile"]["elapsed_ms"])
                out["solved"] = best["idx"]
                out["fastest_ok"] = best["idx"]
            return finalize(out)

        feedback = []
        for idx, script in enumerate(tries):
            r = attempt(script, use_profile=False)
            if closed(r):
                return finalize({"solved": idx})
            errors = [
                m["text"][:240]
                for m in r.get("messages", [])
                if m.get("severity") in ("error", "warning")
            ]
            targets = [g["target"][:240] for g in r.get("proof_state", {}).get("goals", [])]
            feedback.append((errors or targets or ["no proof state"])[:2])
        return finalize({"feedback": feedback})

    def probe(
        self,
        file: str | None = None,
        line: int | None = None,
        column: int | None = None,
        tries: list[str] | None = None,
        mode: str = "tactic",
        profile: bool = False,
        probes: list[dict[str, Any]] | None = None,
    ) -> dict[str, Any]:
        self._handle_workspace_changes()
        if probes is not None:
            if file is not None or line is not None or column is not None:
                raise ValueError("pass either (file, line, column) or probes, not both")
            results = []
            for item in probes:
                results.append(
                    self._probe_one(
                        item["file"],
                        item["line"],
                        item["column"],
                        item.get("tries"),
                        mode=item.get("mode", mode),
                        profile=bool(item.get("profile", profile)),
                    )
                )
            return {"results": results}
        if file is None or line is None or column is None:
            raise ValueError("file, line, and column are required when probes is omitted")
        return self._probe_one(file, line, column, tries, mode=mode, profile=profile)

    def context(
        self,
        files: list[str] | None = None,
        *,
        include_todos: bool = True,
        excerpt_radius: int = 4,
    ) -> dict[str, Any]:
        self._handle_workspace_changes()
        if files is None:
            return {
                "modules": [
                    {
                        "file": rel,
                        "module": info.module,
                        "is_module": info.is_module_file,
                        "deps": self.graph.deps.get(rel, []),
                        "consumers": self.graph.consumers.get(rel, []),
                    }
                    for rel, info in sorted(self.graph.by_path.items())
                ]
            }
        targets = [self._validate_rel_lean(f, must_exist=True) for f in files]
        if include_todos:
            self.ensure_deps_ready(targets)
        out_files = []
        for rel in targets:
            info = self.graph.by_path[rel]
            full = self.root / rel
            entry: dict[str, Any] = {
                "file": rel,
                "module": info.module,
                "is_module": info.is_module_file,
                "imports": [
                    {"mod": e.module, "pub": e.is_public} for e in info.imports
                ],
                "local_deps": self.graph.deps.get(rel, []),
                "direct_consumers": self.graph.direct_consumers([rel]),
                "transitive_consumers": self.graph.transitive_consumers([rel]),
                "decls": _extract_decls(full),
            }
            focus_lines: list[int] = []
            if include_todos:
                sync_res = self._sync_or_refresh(rel)
                errs = [_compact_diag(i) for i in sync_res.get("diagnostics", {}).get("items", [])]
                entry["errors"] = errs
                focus_lines.extend(e["line"] for e in errs)
                if "version" in sync_res:
                    todos = self._collect_todos(rel, sync_res["version"])
                    entry["todos"] = todos
                    focus_lines.extend(t["line"] for t in todos if "line" in t)
            excerpts = _extract_excerpts(full, focus_lines, excerpt_radius)
            if excerpts:
                entry["excerpts"] = excerpts
            out_files.append(entry)
        return {"files": out_files}

    def edit_and_check(
        self,
        edits: list[dict[str, Any]],
        *,
        recheck_consumers: str = "transitive",
        save: str | bool = "deps",
        include_todos: bool = True,
        diagnostics: str = "errors",
    ) -> dict[str, Any]:
        # Validate and stage all edits in memory (supporting multiple sequential hunks on one file)
        # before touching disk.
        staged: dict[str, str | None] = {}
        order: list[str] = []
        for ed in edits:
            rel = self._validate_rel_lean(ed["file"], must_exist=False)
            full = self.root / rel
            if rel not in order:
                order.append(rel)
            if ed.get("delete"):
                if rel in staged:
                    if staged[rel] is None:
                        raise FileNotFoundError(f"cannot delete already-deleted file: {rel}")
                elif not full.is_file():
                    raise FileNotFoundError(f"cannot delete missing file: {rel}")
                staged[rel] = None
            elif "content" in ed:
                staged[rel] = ed["content"]
            elif "old" in ed and "new" in ed:
                if rel in staged:
                    if staged[rel] is None:
                        raise FileNotFoundError(f"cannot patch deleted file: {rel}")
                    text = staged[rel]
                else:
                    if not full.is_file():
                        raise FileNotFoundError(f"cannot patch missing file: {rel}")
                    text = full.read_text(encoding="utf-8")
                count = text.count(ed["old"])
                if count != 1:
                    raise ValueError(f"expected unique match for edit in {rel}, found {count}")
                staged[rel] = text.replace(ed["old"], ed["new"], 1)
            else:
                raise ValueError(f"edit for {rel} must specify delete, content, or old+new")

        touched: list[str] = []
        for rel in order:
            new_text = staged[rel]
            full = self.root / rel
            if new_text is None:
                full.unlink()
            else:
                full.parent.mkdir(parents=True, exist_ok=True)
                full.write_text(new_text, encoding="utf-8")
                touched.append(rel)

        return self.check(
            files=touched if touched else None,
            recheck_consumers=recheck_consumers,
            save=save,
            include_todos=include_todos,
            diagnostics=diagnostics,
        )


def dispatch(ctrl: WorkspaceController, method: str, params: dict[str, Any], *, allow_edits: bool = False) -> dict[str, Any]:
    tools = [CHECK_TOOL, PROBE_TOOL, CONTEXT_TOOL]
    if allow_edits:
        tools.append(EDIT_AND_CHECK_TOOL)

    if method == "initialize":
        return dict(
            protocolVersion="2025-11-25",
            capabilities={"tools": {}},
            serverInfo=dict(name="beam-workspace", version="1"),
        )
    if method == "ping":
        return {}
    if method == "tools/list":
        return {"tools": tools}
    if method == "tools/call":
        name = params.get("name")
        args = params.get("arguments") or {}
        try:
            if name == "check":
                val = ctrl.check(**args)
            elif name == "probe":
                val = ctrl.probe(**args)
            elif name == "context":
                val = ctrl.context(**args)
            elif name == "edit_and_check" and allow_edits:
                val = ctrl.edit_and_check(**args)
            else:
                raise LookupError(f"unknown tool: {name}")
            return dict(
                content=[
                    dict(
                        type="text",
                        text=json.dumps(val, ensure_ascii=False, separators=(",", ":")),
                    )
                ]
            )
        except (KeyError, TypeError, ValueError, OSError, RuntimeError, BeamCallError) as e:
            return dict(isError=True, content=[dict(type="text", text=str(e)[:600])])
    raise LookupError(method)


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--server", default="lean-beam-mcp")
    p.add_argument("--allow-edits", action="store_true")
    a = p.parse_args()
    ctrl = WorkspaceController(a.server, a.root)
    try:
        for line in sys.stdin:
            reply: dict[str, Any] = dict(jsonrpc="2.0", id=None)
            try:
                msg = json.loads(line)
                if not isinstance(msg, dict) or not isinstance(msg.get("method"), str):
                    raise TypeError()
                if "id" not in msg:
                    continue
                reply["id"] = msg["id"]
                reply["result"] = dispatch(
                    ctrl, msg["method"], msg.get("params", {}), allow_edits=a.allow_edits
                )
            except json.JSONDecodeError:
                reply["error"] = dict(code=-32700, message="Parse error")
            except LookupError:
                reply["error"] = dict(code=-32601, message="Unknown method")
            except (AttributeError, TypeError):
                reply["error"] = dict(code=-32600, message="Invalid request")
            print(json.dumps(reply), flush=True)
    finally:
        ctrl.close()


if __name__ == "__main__":
    main()
