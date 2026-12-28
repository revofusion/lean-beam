"""Compact, single-project Lean proof probe. Trusted local projects and tactic text only."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import textwrap

TOOL = dict(name="probe", description=(
    "Lean proof at saved file, zero-based line and UTF-16 column. Omit tries for goals. "
    "Otherwise pass ordered tactics. Returns first closing index (0-based) or feedback. "
    "Speculative only. Edit and check the declaration separately."),
    inputSchema=dict(type="object", required=["file", "line", "column"],
        additionalProperties=False, properties=dict(
            file=dict(type="string"), line=dict(type="integer", minimum=0),
            column=dict(type="integer", minimum=0),
            tries=dict(type="array", maxItems=32, items=dict(type="string", minLength=1)))))


class Beam:
    def __init__(self, command, root):
        self.root = Path(root).resolve(strict=True)
        self.proc = subprocess.Popen(command if isinstance(command, list) else [command, "--toolset", "core"], cwd=self.root,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     text=True, encoding="utf-8")
        self.sequence = 0
        try:
            self.rpc("initialize", dict(protocolVersion="2025-11-25", capabilities={},
                                        clientInfo=dict(name="compact", version="1")))
            self.send(dict(method="notifications/initialized"))
        except BaseException:
            self.close()
            raise

    def close(self):
        self.proc.stdin.close()
        self.proc.wait()
        self.proc.stdout.close()

    def send(self, msg):
        print(json.dumps(dict(jsonrpc="2.0", **msg)), file=self.proc.stdin, flush=True)

    def rpc(self, method, params):
        self.sequence += 1
        self.send(dict(id=self.sequence, method=method, params=params))
        for line in self.proc.stdout:
            r = json.loads(line)
            if r.get("id") != self.sequence:
                continue
            if "error" in r:
                raise RuntimeError(r["error"])
            result = r["result"]
            if result.get("isError"):
                raise RuntimeError(result["content"])
            return result
        raise RuntimeError("Beam exited")

    def call(self, method, **args):
        args["workspace"] = {"root": str(self.root)}
        return self.rpc("tools/call", dict(name="lean_" + method, arguments=args))["structuredContent"]


def closed(r):
    return r.get("success") and r.get("proof_state", {}).get("goals") == [] and not any(
        x.get("severity") in ("warning", "error") for x in r.get("messages", []))


def goals(items):
    return [dict(context=[" ".join(h["names"]) + " : " + h["type"] for h in g["hyps"]],
                 target=g["target"]) for g in items]


def batch(tries):
    # Let Lean backtrack at the tactic boundary. 'done' rejects partial results.
    return "first\n" + "\n".join(
        f'| (trace "compact#{i}"\n' + textwrap.indent(t, "   ") + "\n   done)"
        for i, t in enumerate(tries))


def probe(beam, file, line, column, tries=None):
    if any(type(n) is not int or n < 0 for n in (line, column)):
        raise ValueError("invalid position")
    path = (beam.root / file).resolve(strict=True).relative_to(beam.root)
    if path.suffix != ".lean":
        raise ValueError("expected .lean")
    if tries is None:
        tries = []
    if not isinstance(tries, list) or len(tries) > 32 or any(
            not isinstance(t, str) or not t.strip() for t in tries):
        raise ValueError("expected up to 32 nonempty tactic strings")
    path_from_root = beam.root / path
    source = path_from_root.read_bytes()
    version = beam.call("update", path=str(path))["version"]
    pos = dict(path=str(path), version=version, line=line, character=column)

    def attempt(script):
        return beam.call("run_at", **pos, text=script)

    def result(value):
        if path_from_root.read_bytes() != source:
            raise RuntimeError("file changed, retry")
        return value

    if not tries:
        return result(goals(beam.call("goals", **pos, mode="before")["goals"]))
    if len(tries) > 1:
        combined = attempt(batch(tries))
        if closed(combined):
            for trace in reversed(combined.get("traces", [])):
                tag = trace.strip()
                if tag.startswith("compact#") and tag[8:].isdigit():
                    i = int(tag[8:])
                    # Trace output is only a hint. Replay the original in isolation.
                    if i < len(tries) and closed(attempt(tries[i])):
                        return result({"solved": i})
                    break
    feedback = []
    for i, script in enumerate(tries):
        r = attempt(script)
        if closed(r):
            return result({"solved": i})
        errors = [m["text"][:240] for m in r.get("messages", [])
                  if m["severity"] in ("error", "warning")]
        targets = [g["target"][:240] for g in r.get("proof_state", {}).get("goals", [])]
        feedback.append((errors or targets or ["no proof state"])[:2])
    return result({"feedback": feedback})


def dispatch(beam, method, params):
    if method == "initialize":
        return dict(protocolVersion="2025-11-25", capabilities={"tools": {}},
                    serverInfo=dict(name="beam-compact", version="1"))
    if method == "ping":
        return {}
    if method == "tools/list":
        return {"tools": [TOOL]}
    if method == "tools/call" and params.get("name") == TOOL["name"]:
        try:
            value = probe(beam, **params["arguments"])
            return dict(content=[dict(type="text", text=json.dumps(
                value, ensure_ascii=False, separators=(",", ":")))])
        except (KeyError, TypeError, ValueError, OSError, RuntimeError) as e:
            return dict(isError=True, content=[dict(type="text", text=str(e)[:600])])
    raise LookupError(method)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--server", default="lean-beam-mcp")
    a = p.parse_args()
    beam = Beam(a.server, a.root)
    try:
        for line in sys.stdin:
            reply = dict(jsonrpc="2.0", id=None)
            try:
                msg = json.loads(line)
                if not isinstance(msg, dict) or not isinstance(msg.get("method"), str):
                    raise TypeError()
                if "id" not in msg:
                    continue
                reply["id"] = msg["id"]
                reply["result"] = dispatch(beam, msg["method"], msg.get("params", {}))
            except json.JSONDecodeError:
                reply["error"] = dict(code=-32700, message="Parse error")
            except LookupError:
                reply["error"] = dict(code=-32601, message="Unknown method")
            except (AttributeError, TypeError):
                reply["error"] = dict(code=-32600, message="Invalid request")
            print(json.dumps(reply), flush=True)
    finally:
        beam.close()


if __name__ == "__main__":
    main()
