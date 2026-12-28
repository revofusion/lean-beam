"""Plan tactics for independent Std obligations together, then replay them locally."""

import json
import re
import subprocess
import time
from pathlib import Path

import omp_trials as omp
from compact import Beam, probe, batch, closed
from tasks import TASKS

PLAN = """Route each Lean 4 theorem to a tactic. Output ONLY a JSON array of strings,
one per theorem in order. Each string must be either simp, omega, grind, or
induction X where X is a list argument. Add generalizing Y after X for a changing
accumulator Y. The runner unfolds local definitions and tries simp_all, split
and omega after induction. Just select strategies, no explanations."""


def compile_plan(decl, strategy):
    """Generate only fixed tactic templates using names present in the input."""
    if not isinstance(strategy, str):
        return []
    if strategy in ("simp", "omega", "grind"):
        return [strategy]
    m = re.fullmatch(r"induction (\w+)(?: generalizing (\w+))?", strategy)
    if not m:
        return []
    names = set(re.findall(r"\b\w+\b", decl.split("theorem target")[-1]))
    if any(arg and arg not in names for arg in m.groups()):
        return []
    defs = re.findall(r"^def (\w+)", decl, flags=re.MULTILINE)
    simp = "simp_all" + (" [" + ", ".join(defs) + "]" if defs else "")
    base = strategy + " <;> " + simp
    return [base, base + " <;> split <;> omega", base + " <;> omega"]


def upstream(b, path, line, candidates):
    version = b.call("update", path=path)["version"]

    def attempt(script):
        return b.call(
            "run_at", path=path, line=line, character=2, version=version, text=script
        )

    if len(candidates) > 1:
        group = attempt(batch(candidates))
        if closed(group):
            i = int(group["traces"][-1].split("#")[-1])
            if closed(attempt(candidates[i])):
                return {"solved": i}
    for i, t in enumerate(candidates):
        if closed(attempt(t)):
            return {"solved": i}
    return {}


def run(obligations, rep, direct=False):
    started = time.perf_counter()
    omp.SYSTEM = PLAN
    plans, usage = omp.generate("\n\n".join(obligations.values()))
    if not isinstance(plans, list) or len(plans) != len(obligations):
        plans = [None] * len(obligations)
    # A shared file keeps imports and command elaboration warm for every goal.
    src = "import Std\n"
    path = f"Plan{rep}.lean"
    checks, lines = [], []
    for i, ((name, decl), strategy) in enumerate(zip(obligations.items(), plans)):
        src += f"namespace Job{i}\n" + decl + " := by\n"
        lines.append(src.count("\n"))
        src += f"  skip\nend Job{i}\n"
        candidates = compile_plan(decl, strategy)
        result = {"task": name, "success": False, "candidates": candidates}
        if candidates:
            result["strategy"] = strategy
        checks.append(result)
    with (omp.ROOT / path).open("x") as f:
        f.write(src)
    b = Beam(omp.SERVER, omp.ROOT)
    final = "import Std\n"
    try:
        for i, (record, line) in enumerate(zip(checks, lines)):
            if not record["candidates"]:
                continue
            value = (
                upstream(b, path, line, record["candidates"])
                if direct
                else probe(b, path, line, 2, record["candidates"])
            )
            if "solved" in value:
                proof = record["candidates"][value["solved"]]
                record["proof"] = proof
                final += f"namespace Job{i}\n" + obligations[record["task"]]
                final += f" := by\n  {proof}\n#print axioms target\nend Job{i}\n"
    finally:
        b.close()
    check = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=omp.ROOT,
        input=final,
        text=True,
        capture_output=True,
        check=False,
        timeout=90,
    )
    for i, record in enumerate(checks):
        if "proof" in record:
            key = f"Job{i}.target"
            audit = next(
                (
                    line
                    for line in check.stdout.splitlines()
                    if f"'{key}'" in line and "axioms" in line
                ),
                "",
            )
            record["audit"] = audit.replace(key, "target") + "\n"
            record["success"] = bool(
                audit and check.returncode == 0 and "sorryAx" not in audit
            )
    return dict(
        model=omp.MODEL,
        rep=rep,
        seconds=time.perf_counter() - started,
        usage=usage,
        tokens=sum(usage.values()),
        checks=checks,
        inner_calls=b.sequence - 1,
    )


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser()
    cli.add_argument("input", nargs="?")
    cli.add_argument("--direct", action="store_true")
    args = cli.parse_args()

    # A custom file is a JSON object of trusted, public, self-contained declarations.
    declarations = (
        json.loads(Path(args.input).read_text())
        if args.input
        else {name: decl for name, (decl, _) in TASKS.items()}
    )
    for rep in range(2):
        print(
            json.dumps(run(declarations, rep, args.direct), ensure_ascii=False),
            flush=True,
        )
