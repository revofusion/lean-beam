"""Paired local test. No model. Times include the outer stdio transport."""
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time
from compact import Beam, closed, batch
from tasks import TASKS, source

root = Path(os.environ["TEST_PROJECT"]).resolve()
server = os.environ["BEAM_SERVER"]
adapter = str(Path(__file__).with_name("compact.py").resolve())
rows = []


def run(mode, rep):
    command = server if mode != "compact" else [sys.executable, adapter, str(root), "--server", server]
    b = Beam(command, root)
    try:
        schema = b.rpc("tools/list", {})
        for name, (_, proof) in TASKS.items():
            path = "Probe_" + name + ".lean"
            line = len(source(name).splitlines()) - 1
            pos = dict(path=path, line=line, character=2)
            candidates = ["rfl", "assumption", "constructor", "decide", "trivial", "skip", proof]
            for iteration in range(4):
                turns = []
                def tool(method, args):
                    if mode != "compact":
                        args = dict(args, workspace={"root": str(root)})
                    result = b.rpc("tools/call", dict(name=method, arguments=args))
                    turns.append((method, args, result["content"]))
                    return result
                start = time.perf_counter()
                if mode != "compact":
                    version = tool("lean_update", dict(path=path))["structuredContent"]["version"]
                    solved = None
                    indices = range(len(candidates))
                    if mode == "first":
                        r = tool("lean_run_at", dict(pos, version=version, text=batch(candidates)))
                        state = r["structuredContent"]
                        assert closed(state)
                        indices = [int(state["traces"][-1].split("#")[-1])]
                    for i in indices:
                        script = candidates[i]
                        r = tool("lean_run_at", dict(pos, version=version, text=script))
                        if closed(r["structuredContent"]):
                            solved = i
                            break
                else:
                    r = tool("probe", dict(file=path, line=line, column=2, tries=candidates))
                    solved = json.loads(r["content"][0]["text"]).get("solved")
                elapsed = (time.perf_counter() - start) * 1000
                assert solved == len(candidates)-1, (name, mode, solved, turns[-1])
                row = dict(rep=rep, mode=mode, task=name, iteration=iteration, ms=elapsed,
                           schema_bytes=len(json.dumps(schema).encode()), calls=len(turns),
                           visible_bytes=len(json.dumps(turns, ensure_ascii=False,
                             separators=(",", ":")).encode()), winner=solved)
                rows.append(row)
                print(json.dumps(row), flush=True)
    finally:
        b.close()


if __name__ == "__main__":
    for name in TASKS:
        with (root / ("Probe_" + name + ".lean")).open("x") as f:
            f.write(source(name))
    for i in range(6):
        for mode in list(itertools.permutations(("upstream", "first", "compact")))[i]:
            run(mode, i)
    for mode in ("upstream", "first", "compact"):
        for cold in [True, False]:
            subset = [r for r in rows if r["mode"] == mode and (r["iteration"] == 0) == cold]
            print(mode, "open" if cold else "warm", {k:statistics.median(r[k] for r in subset)
                for k in ["ms", "calls", "visible_bytes", "schema_bytes"]}, file=sys.stderr)
