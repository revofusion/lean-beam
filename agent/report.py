"""Validate the paired JSONL records and summarize usage without dropping failed trials."""

import json
import statistics
import sys
from pathlib import Path

from tasks import TASKS


def summarize(path):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()]
    pairs = {(r["task"], r["rep"], r["mode"]): r for r in rows}
    assert len(pairs) == len(rows) == 4 * len(TASKS)
    for mode in ("first", "compact"):
        selected = [pairs[name, rep, mode] for name in TASKS for rep in (0, 1)]
        wins = sum(r["success"] for r in selected)
        tokens = sum(r["tokens"] for r in selected)
        elapsed = sum(r["seconds"] for r in selected)
        usage = {
            key: sum(step["usage"][key] for r in selected for step in r["rounds"])
            for key in ("input", "output", "cacheRead", "cacheWrite")
        }
        assert tokens == sum(usage.values())
        assert all(r["model"] == "flare/DeepSeek-V4.1-Flash" for r in selected)
        print(mode, wins, "of", len(selected), "accepted")
        print("Usage", usage, "total", tokens)
        print("Total wall seconds", round(elapsed, 2))
        print("Model turns", sum(len(r["rounds"]) for r in selected))
        print("MCP calls", sum(r["tool_calls"] for r in selected))
        if wins:
            print("Tokens per accepted proof", round(tokens / wins, 2))
            print("Seconds per accepted proof", round(elapsed / wins, 2))
    common = [
        (r, pairs[name, rep, "compact"])
        for (name, rep, mode), r in pairs.items()
        if mode == "first" and r["success"] and pairs[name, rep, "compact"]["success"]
    ]
    print("Both accepted", len(common))
    if common:
        for key in ("seconds", "tokens", "tool_calls"):
            print(
                key,
                "median paired upstream / compact",
                round(statistics.median(a[key] / b[key] for a, b in common), 3),
            )


if __name__ == "__main__":
    summarize(sys.argv[1])
