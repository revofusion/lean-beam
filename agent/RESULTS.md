# What sped up proof work?

Use the shared planner when several independent obligations fit basic induction, simp, omega or grind. Keep full Beam available for unsupported tactics and inspection. The biggest saving came from asking the model for a strategy per goal in a single turn and expanding those strategies locally. The compact transport by itself missed both 10× targets.

## OMP on six development statements

OMP 19.8.14, flare/DeepSeek-V4.1-Flash, low effort, Apple silicon, four Lean threads. Both arms used the same bundled Beam 0.2.0 at af3ebb9e7a45ce788762ce1739c5bd0ec165c647 under Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b). Six tasks, two repetitions. Time includes model calls, server startup, tactic trials and kernel checks. Usage includes cached input. All 36 accepted results below passed a second independent Lean replay. Some proofs rely on standard Lean axioms including propext, Classical.choice and Quot.sound. No new axioms or sorryAx were used.

| Workflow | Accepted | Total seconds | Total tokens | OMP turns |
|---|---:|---:|---:|---:|
| Upstream with client-side first and replay, one obligation at a time | 12/12 | 357.89 | 76,937 | 14 |
| Compact probe, one obligation at a time | 12/12 | 335.80 | 68,966 | 13 |
| Fork planner, six obligations per module | 12/12 | 11.36 | 2,673 | 2 |

The first two rows alternate order by task and repetition. External MCP calls fell from 40 to 12. The median paired ratios for time and tokens were 0.952× and 0.994×, respectively. Totals are sensitive to long generations. The headless controller passes failed attempts and feedback to OMP. It does not expose the tool schemas to the model. Most proofs closed before a second turn. A pilot that incorrectly rejected local definition names was stopped and discarded before both arms were run again.

The third row uses a different workflow developed on these tasks, measured after the paired test. Compared with individual upstream runs, this workflow used **31.5× less wall time and 28.8× fewer tokens** for the same 12 accepted proofs. It asks the model for much less general output, shares imports and checks a whole module together. Those ratios cannot establish a faster Lean backend or gains on unrelated projects. There are only six unique statements.

Raw data and commands are in [model.jsonl](model.jsonl), [plans.jsonl](plans.jsonl) and [the guide](README.md).

## Tool-only control

The separate Linux x86-64 test used the pinned source-built upstream d0018d0e48e00818d993f163e771c733bf5ba8b9 on Lean 4.38.0-rc1. The 432 measurements covered all six orders of three workflows with seven fixed alternatives. Warm medians were 75.4 ms sequential, 42.4 ms batched upstream, and 43.8 ms through the adapter. Median serialized exposed payloads were 5233, 1560 and 221 bytes respectively. The adapter takes one external call versus three for batched upstream. Most savings come from Lean backtracking and avoiding repetitive context. [Raw timings](tool.jsonl) and [medians](tool-summary.txt).

## Transfer control and limits

Running the fork planner with `--direct` delegates probes directly to upstream instead of the compact probe function. It reached 12/12 in 32.08 s with 5,128 tokens and all 12 independent replays passed. The model selected identical strategies. Both planning runs use the fork’s strategy compiler and shared module driver. The direct control ran later and overlapped the supplemental test. Generation variability and contention prevent attributing the time or token differences between these two planning runs to the transport. The large gain transfers to upstream when using the new workflow. [Control records](direct.jsonl).

On [six additional obligations](extra.json) written after fixing the strategy templates, the planner solved **10/12** across two runs. All ten winners replayed successfully. Both runs missed preservation of Nodup under reversal. The model selected the same strategies in both runs, yet took 4.68 s / 1,020 tokens and 84.65 s / 15,394 tokens, respectively. This is a direct warning against treating the headline ratios as stable. No paired baseline was run on these extra tasks. [Supplementary records](extra.jsonl).

Use a fresh Lean 4.38.0-rc2 project and the SDK's bin/lean-beam-mcp for reproducing these model trials. The supplied raw data includes provider usage fields, accepted tactic strings and axiom reports. Invalid generations count toward usage. The controller records rejected counts instead of publishing rejected model text.

## Multi-file workspace benchmarks (Lean 4.38.0-rc2, Linux x86-64)

All benchmarks below ran on Linux x86-64 under pinned Lean `4.38.0-rc2` (`f0762daa887268d43a6198ba4c4eed7f8e3ad59b`), bundled upstream `lean-beam-mcp` `0.2.0` (`af3ebb9e7a45ce788762ce1739c5bd0ec165c647`), `lean-lsp-mcp` `0.33.0`, and `LEAN_NUM_THREADS=4` on a heavily loaded shared host (load averages >200 on 64 cores; IQRs reflect host contention). Every accepted task across every arm passed an independent fresh `lake clean && lake build` plus a fresh `lake env lean --stdin` kernel replay checking exact immutable expected theorem types (`example : <expected> := @<name>`), required `#guard` assertions, structural invariants, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`; rejecting `sorryAx`, `native_decide`, `bv_decide` native axioms, or custom axioms).

### 1. Deterministic multi-file tool benchmark (63/63 OK, 3 cyclic arm orderings)

Measures MCP schema size, external tool calls, visible payload bytes, and wall time across three real stdio MCP servers on identical multi-file projects (zero model variance). Raw records in [tool-multi.jsonl](tool-multi.jsonl).

| Workload | Cold/Warm | `lean-lsp-mcp` 0.33.0 | `upstream-beam` 0.2.0 (`core`) | `workspace-beam` (modified) |
|---|---|---:|---:|---:|
| **MCP tool schema** | — | 46,130 B (22 tools) | 9,325 B (11 tools) | **3,217 B** (3 tools; 14.3× vs LSP, 2.9× vs Beam) |
| `dep_edit_consumer_recheck` (3-file break+fix) | cold | 7,306 ms (IQR 3,764–14,684) · 4 calls · 2,416 B | 5,449 ms (IQR 5,071–11,146) · 8 calls · 8,484 B | 6,412 ms (IQR 4,998–17,180) · **2 calls** · **1,145 B** |
| `dep_edit_consumer_recheck` (3-file break+fix) | warm | 4,265 ms (IQR 3,924–4,917) · 4 calls · 2,361 B | 4,352 ms (IQR 4,287–4,901) · 8 calls · 8,462 B | 4,881 ms (IQR 4,456–7,669) · **2 calls** · **1,145 B** |
| `module_split_new_file` (new submodule+import) | cold | 1,856 ms (IQR 1,690–2,204) · 2 calls · 651 B | 1,561 ms (IQR 1,453–1,944) · 2 calls · 1,996 B | 1,640 ms (IQR 1,452–2,367) · **1 call** · **319 B** |
| `multi_pos_tactic_probe` (2 slots × 7 tries, late win) | cold | 2,050 ms (IQR 1,932–2,136) · 2 calls · 6,301 B | 701 ms (IQR 599–760) · 15 calls · 8,547 B | **535 ms** (IQR 533–535) · **1 call** · **341 B** |
| `multi_pos_tactic_probe` (2 slots × 7 tries, late win) | warm | 209.3 ms (IQR 195–227) · 2 calls · 6,301 B | 114.0 ms (IQR 108–121) · 15 calls · 8,548 B | **45.8 ms** (IQR 43–50) · **1 call** · **341 B** |

Key takeaways:
- On warm multi-position tactic probing, `workspace-beam` is **4.57× faster** than `lean-lsp-mcp` (`45.8 ms` vs `209.3 ms`) and **2.49× faster** than `upstream-beam` (`114.0 ms`), using **15× fewer calls** than `upstream-beam` (`1` vs `15`) and **18.5×–25.1× fewer payload bytes** (`341 B` vs `6.3–8.5 KB`).
- On small 3-file dependency rechecks, wall times across all three servers sit within host-load variance (`4.3–4.9 s` warm), while `workspace-beam` cuts external calls **4× vs `upstream-beam`** (`2` vs `8`) and **2× vs `lean-lsp-mcp`** (`2` vs `4`) and cuts payload bytes **7.4× vs `upstream-beam`** (`1,145 B` vs `8,462 B`).

### 2. Deterministic 14-task × 4-arm paired replay benchmark (56/56 kernel-verified)

Replays 14 anonymized public held-out Lean 4.38 tasks ([suite.py](suite.py)) covering dependency/consumer repair, `public import` shaking, 4-file transitive chains with `#guard`, module splits with untouched consumers, multi-file proof bridges, arithmetic, `BitVec`, case splits, broken-proof rewrite repair, generalized list induction (including `nodup_reverse`), `#guard` bug fixes, and Lean 4.38 `@[expose]` compatibility. Each task runs in a fresh isolated workspace with rotating arm order. Raw records in [replay-multi.jsonl](replay-multi.jsonl).

| Arm | Kernel-Verified | Total Wall (s) | Median Wall (s) | Total Steps/Calls | Median Steps | Payload Bytes | Schema Bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| `plain-lake` (read + `lake env lean` + `lake build`) | 14/14 | 97.65 | 6.76 | 192 | 13.5 | 36,837 | 0 |
| `lean-lsp-mcp` 0.33.0 | 14/14 | 134.41 | 9.97 | 187 | 13.0 | 101,912 | 46,130 |
| `upstream-beam` 0.2.0 (`core`) | 14/14 | 109.83 | 7.19 | 305 | 22.0 | 262,084 | 9,325 |
| `workspace-beam` (modified) | **14/14** | 105.74 | **5.65** | **55** | **4.0** | 67,594 | **4,045** |

Key takeaways:
- `workspace-beam` cuts agent round-trips **5.55× vs `upstream-beam`** (`55` vs `305`), **3.49× vs `plain-lake`** (`192`), and **3.40× vs `lean-lsp-mcp`** (`187`), and cuts payload bytes **3.88× vs `upstream-beam`** (`67.6 KB` vs `262.1 KB`).
- Median task wall time improves **1.20×–1.76×** (`5.65 s` vs `6.76 s` / `7.19 s` / `9.97 s`), with proof-heavy tasks (`arith`, `bitvec`, `case_split`, `list_induction`) running **3.0×–7.6× faster** (`1.7–1.9 s` vs `5.3–13.0 s`). Total wall time vs `plain-lake` (`105.7 s` vs `97.7 s`) reflects cold per-task server startup on tiny 1–4 file projects plus one shared-host load spike during `dep_consumer_repair`.

### 3. Matched model-in-the-loop check (`gemini-helium-low`, low effort)

A focused 6-task matched check spanning all 6 task families (`dep_sig_change_repair`, `public_import_shake_repair`, `module_split_reexport`, `proof_bridge_state_machine`, `bitvec_mask_laws`, `list_induction_generalized`), fresh workspace per run, rotating arm order, exact provider-reported tokens (note: `agy` CLI attaches a ~13.3k-token base system prompt per turn, so output+thinking tokens and turns are reported alongside total tokens). Raw records in [model-multi.jsonl](model-multi.jsonl).

| Arm | Verified | Total Wall (s) | Per-Accepted (s) | Total Tokens | Output (Think) Tokens | Turns | MCP Calls | Schema B |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `upstream-beam` 0.2.0 (`core`) | 5/6 | 192.42 | 38.48 | 213,851 | 10,514 (8,135) | 13 | 91 | 9,325 |
| `lean-lsp-mcp` 0.33.0 | 5/6 | 136.54 | 27.31 | 146,934 | 8,107 (5,925) | 9 | 50 | 46,130 |
| `compact-beam` (**interface gain**) | **6/6** | **105.92** | **17.65** | 131,928 | 7,427 (5,745) | **8** | **14** | 4,045 |
| `planner-beam` (**combined**) | 5/6 | 125.86 | 25.17 | **131,153** | **4,840 (3,914)** | **8** | 19 | **3,400** |
| `planner-upstream` (transfer, 3 proof tasks) | 2/3 | 42.61 | 21.30 | 69,065 | 2,053 (1,782) | 4 | 12 | 3,400 |

Interface gain vs planner gain and failures:
- **Interface gain (`compact-beam`):** Achieved the only **6/6** verified score (solving `list_induction_generalized`, which both `lean-lsp-mcp` and `upstream-beam` failed). On commonly accepted tasks, paired medians vs `upstream-beam` were **2.44× wall**, **1.97× tokens**, **7.33× MCP calls** (`n=5`); vs `lean-lsp-mcp` were **1.48× wall**, **1.00× tokens**, **4.50× MCP calls** (`n=5`).
- **Combined planner (`planner-beam`) & transfer control (`planner-upstream`):** On the 3 `multifile_edit` tasks, `planner-beam` solved **3/3 in 36.74 s** with **6 MCP calls** and **49,044 tokens** (2.65× faster and 9.3× fewer calls than `upstream-beam`; 1.78× faster and 4.5× fewer calls than `lean-lsp-mcp`). Across all 6 tasks it cut output tokens to **4,840** (vs `7,427`–`10,514`). Both `planner-beam` and `planner-upstream` failed `proof_bridge_state_machine` (`Lab.Sim.run_sim` left `sorryAx`) because the initial planner only collected local `def`s from the current file and omitted imported local workspace definitions (`Lab.Spec.run`, `Lab.Spec.step`, `Lab.Impl.fastRun`).
- **Post-fix verification:** Adding cross-module imported-`def` discovery to [planner.py](planner.py) resolved `proof_bridge_state_machine` **2/2** in **1 turn / 7.16 s / 205 output tokens** (independently kernel-verified, standard axioms only). On the 6 original held-out obligations in [extra.json](extra.json), `gemini-helium-low` solved **5/6** in 2 turns / 14.71 s (missing `dedup_reverse` because the model emitted Mathlib's `List.nodup_reverse` instead of `induction xs`, whereas `compile_strategy("induction xs")` deterministically closes **6/6** in `test_planner.py`).

### 4. Proven gains vs trace-estimated bounds (anonymized production aggregates)

Aggregate analysis of 6,028 deduplicated tool events across 26 real Lean engineering sessions (92.3% touching ≥2 Lean files, median 56.5 files/session, 43.88 hours total tool wall time; private corpus kept strictly outside this repo) showed:
- **77.2% of tool wall time** was spent in Lean feedback loops: `lake build` (36.4%, median 62.8 s even for 1-module builds), `lake env lean` (33.1%: 452 file checks @ 51.6 s med, 326 profiled runs @ 19.7 s med, 216 `--stdin` probes @ 10.6 s med), and 17 `lean-mcp` CLI calls (7.7%, median 579.5 s with 4 timeouts).
- **16.7% of wall time** (`git`/policy/audit gates 7.6%, misc shell 9.1%) plus required final clean builds sit **outside Beam's scope**. By Amdahl's Law, a general **100× end-to-end session speedup is not achievable** from Lean tooling alone.
- **Proven vs estimated:** Directly measured, kernel-verified gains are **3.4×–5.55× fewer steps** (deterministic 14-task replay), **4.5×–8.5× fewer MCP calls** and **1.48×–3.29× wall speedup** (matched `gemini-helium-low` check), and **4.57× warm tactic-probe speedup** (`45.8 ms` vs `209.3 ms`). On large-import modules where cold `--stdin`/profiled `lake env lean` takes 10.6–19.7 s, warm Beam `probe` (`~46–500 ms`) projects **20×–200× inner-probe speedup** and **~2×–4× whole-session wall-time reduction** — these large-repo projections remain **estimates**, not yet measured end-to-end on a multi-thousand-module repo.
