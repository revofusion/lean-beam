# Compact proof probes

This optional Python 3.10+ stdio server keeps an upstream Beam core session open in one project. It exposes a single tool, `probe`. No changes to Lean, the kernel, the existing broker or global agent settings are needed. Use a trusted local project only. Lean tactics can run code.

After installing Beam from this checkout, launch the following command through your MCP client.

    python3 /absolute/path/to/agent/compact.py /absolute/path/to/project --server /absolute/path/to/lean-beam-mcp

Example arguments for a tactic at the third line, after two spaces, with a zero-based UTF-16 column:

    {"file":"Main.lean","line":2,"column":2,"tries":["rfl","simp","omega"]}

Omit `tries` to inspect goals. Provide up to 32 complete alternatives to get a zero-based `solved` index or failure feedback. Each probe updates the document version, asks Lean to backtrack over alternatives using `first` and `done`, then independently replays the indicated candidate. Parser failures or missing traces fall back to separate trials. Tactical closure is speculative. **Save the chosen proof and check the full declaration.** The server never applies edits or writes module artifacts. Run ordinary Beam separately for navigation, cancellation, persistent handles, and multi-file operations. The adapter processes one request at a time and supports the 2025-11-25 stdio handshake.

## Reproduce

Use an empty project and run from the repository root with the same installed Beam for every arm.

    export BEAM_SERVER="$HOME/.local/bin/lean-beam-mcp"
    export TEST_PROJECT="$(mktemp -d)"
    cp lean-toolchain "$TEST_PROJECT/"
    echo 'name = "prooflab"' > "$TEST_PROJECT/lakefile.toml"
    export LEAN_NUM_THREADS=4
    python3 agent/test_compact.py
    python3 agent/bench.py > tool.jsonl

The integration test checks repairs after malformed alternatives, incomplete goals, exact source preservation and independent Lean acceptance. Six small tasks cover recursive map, fold, reverse, a count bound, arithmetic cancellation and list reconstruction. The statements adapt operations in Lean Init.Data.List and Nat with fresh recursive definitions. They are not a held-out production corpus.

The tool test fixes seven alternatives with a late winner. It measures one cold document open and three warm calls per task, cycling all six server orders. Upstream uses update plus one probe per candidate. First uses the same batched Lean tactic and replay as the adapter directly on upstream. Compact includes the additional client transport. Timers exclude process launch and listing tools. Payload bytes serialize exposed calls and text content. They depend on workspace path length and are not token counts.

## Model experiment

Use a disposable isolated project without sensitive files, with OMP already configured for the exact Flare model. Only run this command if authorized to consume the model quota.

    python3 agent/omp_trials.py > model.jsonl

The headless OMP controller sends public obligations and previous feedback. It uses no built-in tools and replays generated tactic alternatives through the actual MCP endpoints. It compares batched upstream with the compact adapter, six candidate slots and six rounds maximum per task, two repetitions in alternating order. Both use low reasoning effort, fresh prompts and the same restricted tactic vocabulary. This is a controller experiment, not autonomous tool discovery. Record rejected generations, provider-reported input, cache and output tokens, and elapsed time including startup, model calls and final Lean replay. Compare totals per accepted proof and report failures. Do not publish raw machine paths or provider metadata.

### Shared proof planning

`python3 agent/plan.py > plans.jsonl` runs two repetitions of another workflow. The same OMP model reads six statements together, selects a strategy for each, and leaves expansion of basic induction, simplification, splitting and arithmetic tactics to the local runner. Beam tests those alternatives in one shared document. A fresh Lean process checks the assembled winners, with scopes separated by namespaces. Any failure in that final module rejects the entire batch. This workflow trades generality for lower generation cost. It only understands a small tactic vocabulary and makes no second model call for failures.

To use your own public fixtures, pass a JSON object mapping labels to self-contained trusted Lean declarations. Each value should end with a theorem named `target` without a proof. The program adds `import Std` and wraps each job in a namespace. Only send declarations that can be shared with the selected model provider. Use a fresh project per execution. For example:

    {"append_id": "theorem target (xs : List Nat) : xs ++ [] = xs"}

Analyze and independently recheck the default benchmark with the following commands. Run only on trusted output since Lean proofs can execute code.

    python3 agent/report.py model.jsonl
    python3 agent/replay.py model.jsonl plans.jsonl

The six built-in statements were used to develop the templates. Results on them measure this specific workflow. To test generalization, use independent obligations and keep unsuccessful tasks in the denominator.

The supplementary set in `agent/extra.json` was written after the templates were fixed. Run it separately with a fresh TEST_PROJECT and `python3 agent/plan.py agent/extra.json`. It is a coverage check, without a matched speed baseline.

[Measured results and limitations](RESULTS.md). To run the transfer control on a fresh TEST_PROJECT, use `python3 agent/plan.py --direct > direct.jsonl`. This keeps the model prompt and shared module driver unchanged while issuing direct upstream calls.

Replay the archived runs on Lean 4.38.0-rc2 with `python3 agent/replay.py agent/model.jsonl agent/plans.jsonl agent/direct.jsonl agent/extra.jsonl`. Audit text is version-sensitive.

## Multi-file workspace adapter, dependency checks, and reusable planner

`agent/workspace.py` builds on the same persistent upstream `lean-beam-mcp --toolset core` session and `agent/depgraph.py` to support multi-file Lean 4.38 workflows (dependency edits, consumer recheck, `module` / `public import` visibility checks, module splits, deleted-module artifact cleanup, speculative command/tactic profiling, and batched multi-position probing):

    python3 /absolute/path/to/agent/workspace.py /absolute/path/to/project --server /absolute/path/to/lean-beam-mcp

Tools exposed (3 read-only/checkpoint tools by default; ~3.2 KB total schema):

- `check`: rescans the local import DAG, handles `lakefile`/`lean-toolchain` drops and deleted-module `.olean` cleanup, checkpoints dirty modules that have downstream consumers via `lean_save` in topological order (`save: "deps"` default), refreshes affected consumers (`lean_refresh`), classifies diagnostics (`timeout`, `visibility`, `guard`, `defeq`, `type_mismatch`, `unsolved_goals`, `unknown_id`, `tactic`, `syntax`), and attaches runnable `lean_todo` goals.
- `probe`: dependency-aware single or batched multi-position (`probes`) speculative tactic or command (`mode: "command"`) probing with optional `profile: true` returning `elapsed_ms`, `phase_spans`, `top_spans`, and `fastest_ok`.
- `context`: returns local imports, direct/transitive consumers, declaration headers, diagnostics/todos, and numbered source excerpts around errors/todos in one call.
- `edit_and_check` (opt-in via `--allow-edits`): validates and stages multi-file / multi-hunk edits in memory before writing, then runs `check` with consumer recheck.

`agent/planner.py` generalizes strategy planning to arbitrary multi-file Lean 4.38 projects: it extracts live `todos`, local definitions, and imported local workspace definitions (for cross-module proof bridges), compiles reusable strategies (`simp`, `arith`, `cases`, generalized `induction`, `rewrite`, `apply`/`exact`, `custom`), tests candidates through Beam backtracking + isolated replay, and runs targeted feedback repair on unsolved goals.

### Reproduce multi-file tests and benchmarks

Run all unit, integration, and anti-gaming kernel-replay negative-control tests (17 tests):

    export BEAM_SERVER="/path/to/lean-beam-mcp"
    export TEST_PROJECT="$(mktemp -d)"
    echo 'leanprover/lean4:v4.38.0-rc2' > "$TEST_PROJECT/lean-toolchain"
    echo 'name = "prooflab"' > "$TEST_PROJECT/lakefile.toml"
    PYTHONPATH=agent LEAN_NUM_THREADS=4 python3 -m unittest discover -s agent -p 'test_*.py' -v

Run the deterministic multi-file tool benchmark (`lean-lsp-mcp`, `upstream-beam`, `workspace-beam`) and the 14-task 4-arm paired replay benchmark (`plain-lake`, `lean-lsp-mcp`, `upstream-beam`, `workspace-beam`, each independently verified by fresh `lake clean && lake build` + exact-statement and standard-axioms `lake env lean --stdin` replay):

    PYTHONPATH=agent LEAN_NUM_THREADS=4 python3 agent/bench_multi.py --mode tool --reps 3 \
      --beam-server "$BEAM_SERVER" --lsp-server "$LSP_SERVER" > agent/tool-multi.jsonl
    PYTHONPATH=agent LEAN_NUM_THREADS=4 python3 agent/replay_bench.py --reps 1 \
      --beam-server "$BEAM_SERVER" --lsp-server "$LSP_SERVER" > agent/replay-multi.jsonl
    python3 agent/report_multi.py agent/tool-multi.jsonl
    python3 agent/report_multi.py agent/model-multi.jsonl
