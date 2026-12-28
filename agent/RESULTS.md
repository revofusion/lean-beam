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
