"""Model-in-the-loop proof trials. Run in a disposable, isolated Lean project."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from compact import Beam, closed, batch
from tasks import TASKS, source

MODEL = "flare/DeepSeek-V4.1-Flash"
ROOT = Path(os.environ["TEST_PROJECT"]).resolve()
SERVER = os.environ["BEAM_SERVER"]
ADAPTER = str(Path(__file__).with_name("compact.py").resolve())
SYSTEM = ("You prove Lean 4.38 obligations. Replace the final skip with tactics. "
          "Return only a JSON array of nonempty tactic strings, each a complete alternative. "
          "No sorry, admit, axioms, custom commands, comments or markdown. "
          "Use only Std. Prefer short proofs. Use feedback to correct failures.")
# Restrict model output to a small tactic vocabulary, never pass it to a shell.
WORDS = set("""induction cases generalizing with nil cons exact apply by intro intros
  simp simp_all simp_all_arith only rw rfl omega decide assumption constructor
  split all_goals first solve trivial done unfold dsimp change have show from
  simp_arith grind aesop subst revert specialize rename_i next case congr
  suffices at using simpa calc Nat List Bool True False true false if then else
  transform keepCount revAcc total rec casesOn recOn succ zero le_refl add_assoc add_comm add_left_comm length_cons length_nil
  append_assoc cons_append nil_append reverse_append reverse_cons append_nil
  reverse_nil add_zero zero_add add_succ succ_add succ_eq_add_one sub_add_cancel
  length take_append_drop target xs ys acc n f p a b c h t hd tl ih x l as bs
  ha hb hc hxs ihxs tail head _""".split()) - {"target"}


def permitted(s):
    return (isinstance(s, str) and 0 < len(s.strip()) <= 1500 and
            re.fullmatch(r"[A-Za-z0-9_ \n.,:;()\[\]<>|=*+→←≤≥⟨⟩·-]+", s) and
            "--" not in s and set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", s)) <= WORDS)


def generate(prompt):
    cmd = ["omp", "--mode", "json", "--no-tools", "--no-session", "--no-skills",
           "--no-context-files", "--thinking", "low", "--model", MODEL,
           "--system-prompt", SYSTEM, "-p", prompt]
    proc = subprocess.run(cmd, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, timeout=150, check=True)
    events = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    messages = [e["message"] for e in events if e.get("type") == "message_end"
                and e.get("message", {}).get("role") == "assistant"]
    if len(messages) != 1:
        raise RuntimeError("Expected one OMP assistant event")
    msg = messages[0]
    if msg.get("provider") != "flare" or msg.get("model") != MODEL.split("/")[1]:
        raise RuntimeError("OMP did not confirm the requested model and provider")
    if msg.get("stopReason") in ("error", "aborted"):
        raise RuntimeError("OMP generation failed")
    usage = msg["usage"]
    count = sum(usage.get(k, 0) for k in ("input", "output", "cacheRead", "cacheWrite"))
    if count <= 0 or usage.get("totalTokens", count) != count:
        raise RuntimeError("Missing or ambiguous usage")
    try:
        items = json.loads("".join(p["text"] for p in msg["content"] if p["type"] == "text"))
    except ValueError:
        items = []
    return items, {k:usage.get(k, 0) for k in ("input", "output", "cacheRead", "cacheWrite")}


def trial(name, mode, rep):
    file = "Model_" + name + ".lean"
    src = source(name)
    line = len(src.splitlines()) - 1
    compact = mode == "compact"
    cmd = [sys.executable, ADAPTER, str(ROOT), "--server", SERVER] if compact else SERVER
    started = time.perf_counter()
    b = Beam(cmd, ROOT)
    record = dict(task=name, rep=rep, mode=mode, model=MODEL, rounds=[], success=False)
    try:
        prompt = src
        if not compact:
            version = b.call("update", path=file)["version"]
        remaining = 6
        for _ in range(6):
            limit = min(remaining, 1 if mode == "upstream" else 6)
            items, usage = generate(prompt + f"\nReturn 1 to {limit} alternatives.")
            step = dict(usage=usage)
            record["rounds"].append(step)
            if isinstance(items, list) and 1 <= len(items) <= limit:
                step["rejected"] = sum(not permitted(t) for t in items)
                items = [t for t in items if permitted(t)]
            else:
                items = []
            if not items:
                step["invalid"] = True
                prompt += "\nInvalid format or unsupported vocabulary. Use simple tactics with minimal names. Return one plain JSON array."
                continue
            remaining -= len(items)
            step["tries"] = items
            if compact:
                raw = b.rpc("tools/call", dict(name="probe", arguments=dict(
                    file=file, line=line, column=2, tries=items)))
                answer = json.loads(raw["content"][0]["text"])
                idx = answer.get("solved")
            else:
                def attempt(script):
                    return b.call("run_at", path=file, line=line, character=2,
                                  version=version, text=script)
                idx = None
                if len(items) > 1:
                    group = attempt(batch(items))
                    if closed(group):
                        hint = int(group["traces"][-1].split("#")[-1])
                        if closed(attempt(items[hint])):
                            idx = hint
                if idx is None:
                    answer = []
                    for j, item in enumerate(items):
                        result = attempt(item)
                        answer.append({k:v for k,v in result.items() if k != "workspace"})
                        if closed(result):
                            idx = j
                            break
            if idx is not None:
                check = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                    input=source(name, items[idx]) + "#print axioms target\n",
                    text=True, capture_output=True, timeout=60)
                record.update(proof=items[idx], audit=check.stdout,
                    success=check.returncode == 0 and "target" in check.stdout
                    and "sorryAx" not in check.stdout and "axioms" in check.stdout)
                break
            if remaining == 0:
                break
            prompt += "\nFailed " + json.dumps(items) + "\n" + json.dumps(answer, ensure_ascii=False)
    finally:
        b.close()
    record.update(seconds=time.perf_counter()-started, tool_calls=b.sequence-1,
                  tokens=sum(sum(x["usage"].values()) for x in record["rounds"]))
    return record


if __name__ == "__main__":
    for name in TASKS:
        with (ROOT / ("Model_" + name + ".lean")).open("x") as f:
            f.write(source(name))
    for rep in range(2):
        for i, name in enumerate(TASKS):
            for mode in (["first", "compact"] if (i+rep)%2 == 0 else ["compact", "first"]):
                print(json.dumps(trial(name, mode, rep), ensure_ascii=False), flush=True)
