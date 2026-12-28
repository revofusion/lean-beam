"""Validate and summarize multi-file tool and model benchmark JSONL records.

Reports solved/total without dropping failures, exact model tokens, end-to-end wall seconds,
tool calls, schema/payload bytes, per-category breakdowns, medians with IQR/min-max uncertainty,
interface-vs-planner separation, and explicit failure details.
"""

from __future__ import annotations

import collections
import json
from pathlib import Path
import statistics
import sys
from typing import Any


def _iqr(vals: list[float]) -> tuple[float, float, float]:
    s = sorted(vals)
    n = len(s)
    med = statistics.median(s)
    q1 = s[n // 4]
    q3 = s[(3 * n) // 4]
    return med, q1, q3


def summarize_tool(path: Path) -> None:
    rows = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    print(f"=== TOOL BENCHMARK ({len(rows)} rows) ===")
    workloads = sorted({r["workload"] for r in rows})
    arms = ["lean-lsp-mcp", "upstream-beam", "workspace-beam"]
    for wl in workloads:
        for cold in (True, False):
            tag = "cold" if cold else "warm"
            sub_any = [r for r in rows if r["workload"] == wl and r["cold"] == cold]
            if not sub_any:
                continue
            print(f"\nWorkload: {wl} ({tag})")
            for arm in arms:
                sub = [r for r in sub_any if r["arm"] == arm]
                if not sub:
                    continue
                ok = sum(1 for r in sub if r["ok"])
                med_ms, q1_ms, q3_ms = _iqr([r["ms"] for r in sub])
                calls = statistics.median(r["calls"] for r in sub)
                vbytes = statistics.median(r["visible_bytes"] for r in sub)
                sbytes = sub[0]["schema_bytes"]
                print(
                    f"  {arm:16s} ok={ok}/{len(sub)} "
                    f"ms_med={med_ms:7.1f} (IQR {q1_ms:.1f}-{q3_ms:.1f}) "
                    f"calls={calls:4.0f} bytes={vbytes:6.0f} schema={sbytes}"
                )


def summarize_model(path: Path) -> None:
    rows = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    print(f"=== MODEL BENCHMARK ({len(rows)} rows) ===")
    arms_present = []
    for a in ("lean-lsp-mcp", "upstream-beam", "compact-beam", "planner-beam", "planner-upstream"):
        if any(r["arm"] == a for r in rows):
            arms_present.append(a)

    for arm in arms_present:
        sub = [r for r in rows if r["arm"] == arm]
        wins = sum(1 for r in sub if r["accepted"])
        tot_s = sum(r["seconds"] for r in sub)
        tot_tok = sum(r["tokens"] for r in sub)
        tot_turns = sum(r["model_turns"] for r in sub)
        tot_calls = sum(r["mcp_calls"] for r in sub)
        med_s, q1_s, q3_s = _iqr([r["seconds"] for r in sub])
        med_t, q1_t, q3_t = _iqr([r["tokens"] for r in sub])
        usage_keys = ("input", "output", "thinking", "cacheRead")
        usage_sum = {k: sum(r.get("usage", {}).get(k, 0) for r in sub) for k in usage_keys}
        print(
            f"\nArm: {arm}  accepted={wins}/{len(sub)}  "
            f"total_s={tot_s:.2f} (med {med_s:.2f}, IQR {q1_s:.2f}-{q3_s:.2f})  "
            f"total_tokens={tot_tok:,} (med {med_t:,.0f}, IQR {q1_t:,.0f}-{q3_t:,.0f})  "
            f"turns={tot_turns}  mcp_calls={tot_calls}"
        )
        print(f"  usage={usage_sum}  schema_bytes={sub[0].get('schema_bytes', 0)}")
        if wins:
            print(
                f"  per_accepted: {tot_s / wins:.2f}s, {tot_tok / wins:,.0f} tokens, "
                f"{tot_calls / wins:.2f} mcp_calls"
            )
        fails = [r for r in sub if not r["accepted"]]
        if fails:
            print("  FAILURES:")
            for f in fails:
                err = f.get("arm_error") or "; ".join(f.get("replay_errors", []))[:160]
                print(f"    - {f['task']} (rep {f['rep']}, stage={f['replay_stage']}): {err}")

    # Split breakdown: proof-only vs multifile_edit tasks
    for kind in ("proof", "multifile_edit"):
        krows = [r for r in rows if r["kind"] == kind]
        if not krows:
            continue
        print(f"\n--- Breakdown by kind: {kind} ---")
        for arm in arms_present:
            sub = [r for r in krows if r["arm"] == arm]
            if not sub:
                continue
            wins = sum(1 for r in sub if r["accepted"])
            print(
                f"  {arm:18s} accepted={wins:2d}/{len(sub):2d}  "
                f"s={sum(r['seconds'] for r in sub):6.2f}  "
                f"tokens={sum(r['tokens'] for r in sub):9,d}  "
                f"turns={sum(r['model_turns'] for r in sub):3d}  "
                f"calls={sum(r['mcp_calls'] for r in sub):3d}"
            )

    # Paired ratios on common accepted tasks
    by_key = {(r["task"], r["rep"], r["arm"]): r for r in rows}
    pairs_to_compare = [
        ("lean-lsp-mcp", "compact-beam", "LSP vs compact-beam (interface)"),
        ("upstream-beam", "compact-beam", "upstream-beam vs compact-beam (interface)"),
        ("upstream-beam", "planner-beam", "upstream-beam vs planner-beam (combined)"),
        ("lean-lsp-mcp", "planner-beam", "LSP vs planner-beam (combined)"),
        ("compact-beam", "planner-beam", "compact-beam vs planner-beam (planner delta)"),
        ("planner-upstream", "planner-beam", "planner-upstream vs planner-beam (transfer control)"),
    ]
    print("\n--- Paired ratios on commonly accepted tasks (A / B; >1 means B is better) ---")
    for a, b, label in pairs_to_compare:
        common = [
            (by_key[(t, rep, a)], by_key[(t, rep, b)])
            for (t, rep, arm) in by_key
            if arm == a
            and (t, rep, b) in by_key
            and by_key[(t, rep, a)]["accepted"]
            and by_key[(t, rep, b)]["accepted"]
        ]
        if not common:
            continue
        s_rat = statistics.median(x["seconds"] / max(0.01, y["seconds"]) for x, y in common)
        t_rat = statistics.median(x["tokens"] / max(1, y["tokens"]) for x, y in common)
        c_rat = statistics.median(x["mcp_calls"] / max(1, y["mcp_calls"]) for x, y in common)
        print(
            f"  {label:52s} n={len(common):2d}  "
            f"med_time={s_rat:.2f}x  med_tokens={t_rat:.2f}x  med_calls={c_rat:.2f}x"
        )


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        p = Path(arg)
        first = json.loads(p.read_text().splitlines()[0])
        if first.get("bench") == "tool":
            summarize_tool(p)
        else:
            summarize_model(p)
