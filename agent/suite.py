"""Broad, anonymized, public held-out Lean 4.38 benchmark suite.

Covers real multi-file and single-file Lean engineering patterns:
  - multi-file dependency edits and consumer breakage repair
  - Lean 4.38 `module` / `public import` shaking and `@[expose]` compatibility
  - module splits with re-exports and untouched consumers
  - multi-file proof bridges and state-machine/codec simulation proofs
  - arithmetic, BitVec (`bv_decide`), case splits, rewrites, proof repair from diagnostics
  - `#guard` tests and bug fixes across dependency boundaries

All tasks are original, self-contained, public synthetic Lean 4.38 projects with immutable
expected-statement contracts verified independently by a fresh Lean kernel process.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path


@dataclass(frozen=True)
class ExpectedTheorem:
    module: str  # Lean module to import in verifier, e.g. "Lab.Sim"
    name: str  # Fully qualified or openable theorem name, e.g. "Lab.Sim.run_sim"
    type_expr: str  # Exact expected Lean type expression checked via `example : <type_expr> := @<name>`


@dataclass(frozen=True)
class SuiteTask:
    id: str
    category: str
    kind: str  # "proof" (tactic obligations only) or "multifile_edit" (edits + proofs)
    summary: str
    prompt: str
    files: dict[str, str]  # relative path -> initial Lean source
    focus_files: tuple[str, ...]
    expected_theorems: tuple[ExpectedTheorem, ...]
    expected_guards: tuple[tuple[str, str], ...] = ()  # (module, "#guard ..." assertion)
    required_files: tuple[str, ...] = ()  # files that must exist after completion
    unchanged_files: tuple[str, ...] = ()  # files that must remain byte-identical
    forbidden_substrings: tuple[tuple[str, str], ...] = ()  # (rel_path, substring_not_allowed)
    build_targets: tuple[str, ...] = ("Lab",)


TASKS: tuple[SuiteTask, ...] = (
    # --- Category A: Multi-file Dependency Edits & Consumer Breakage Repair ---
    SuiteTask(
        id="dep_sig_change_repair",
        category="dep_consumer_repair",
        kind="multifile_edit",
        summary="Update consumers after a dependency constant and helper changed",
        prompt=(
            "Lab/Config.lean updated `budget` from 10 to 12 and added `clampBudget`. "
            "Fix the broken definitions/proofs in Lab/Compute.lean and Lab/Verify.lean "
            "(keeping `Lab/Config.lean` unchanged) and prove `Lab.Verify.verify_budget_bound`."
        ),
        files={
            "Lab/Config.lean": (
                "module\n"
                "namespace Lab.Config\n"
                "@[expose] public def budget : Nat := 12\n"
                "@[expose] public def clampBudget (x : Nat) : Nat := min budget x\n"
                "public theorem clamp_le_budget (x : Nat) : clampBudget x ≤ budget := by\n"
                "  simp [clampBudget, Nat.min_le_left]\n"
                "end Lab.Config\n"
            ),
            "Lab/Compute.lean": (
                "module\n"
                "public import Lab.Config\n"
                "namespace Lab.Compute\n"
                "@[expose] public def alloc (x : Nat) : Nat := Lab.Config.clampBudget x\n"
                "public theorem budget_check : Lab.Config.budget = 10 := rfl\n"
                "public theorem alloc_le (x : Nat) : alloc x ≤ Lab.Config.budget := by\n"
                "  exact Lab.Config.clamp_le_budget x\n"
                "end Lab.Compute\n"
            ),
            "Lab/Verify.lean": (
                "module\n"
                "public import Lab.Compute\n"
                "namespace Lab.Verify\n"
                "public theorem verify_budget_bound (x y : Nat) :\n"
                "    Lab.Compute.alloc x + Lab.Compute.alloc y ≤ 24 := by\n"
                "  sorry\n"
                "end Lab.Verify\n"
            ),
        },
        focus_files=("Lab/Compute.lean", "Lab/Verify.lean"),
        unchanged_files=("Lab/Config.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.Compute", "Lab.Compute.alloc_le", "∀ (x : Nat), Lab.Compute.alloc x ≤ Lab.Config.budget"),
            ExpectedTheorem("Lab.Verify", "Lab.Verify.verify_budget_bound", "∀ (x y : Nat), Lab.Compute.alloc x + Lab.Compute.alloc y ≤ 24"),
        ),
        build_targets=("Lab.Config", "Lab.Compute", "Lab.Verify"),
    ),
    SuiteTask(
        id="public_import_shake_repair",
        category="import_edit",
        kind="multifile_edit",
        summary="Repair consumer after a middle module narrowed `public import` to private `import`",
        prompt=(
            "Lab/Bridge.lean intentionally narrowed `public import Lab.Types` to private `import Lab.Types`. "
            "Do NOT make `Lab.Types` a public import in `Lab/Bridge.lean`. "
            "Instead fix `Lab/Client.lean`'s imports and prove `Lab.Client.client_roundtrip`."
        ),
        files={
            "Lab/Types.lean": (
                "module\n"
                "namespace Lab.Types\n"
                "public structure Packet where\n"
                "  tag : Nat\n"
                "  len : Nat\n"
                "deriving Repr, DecidableEq\n"
                "@[expose] public def bump (p : Packet) : Packet := { p with len := p.len + 1 }\n"
                "end Lab.Types\n"
            ),
            "Lab/Bridge.lean": (
                "module\n"
                "import Lab.Types\n"
                "namespace Lab.Bridge\n"
                "@[expose] public def headerBytes : Nat := 4\n"
                "theorem private_check (p : Lab.Types.Packet) : (Lab.Types.bump p).len = p.len + 1 := rfl\n"
                "end Lab.Bridge\n"
            ),
            "Lab/Client.lean": (
                "module\n"
                "public import Lab.Bridge\n"
                "namespace Lab.Client\n"
                "public theorem client_roundtrip (p : Lab.Types.Packet) :\n"
                "    (Lab.Types.bump p).len + Lab.Bridge.headerBytes = p.len + 5 := by\n"
                "  sorry\n"
                "end Lab.Client\n"
            ),
        },
        focus_files=("Lab/Client.lean",),
        unchanged_files=("Lab/Types.lean", "Lab/Bridge.lean"),
        forbidden_substrings=(("Lab/Bridge.lean", "public import Lab.Types"),),
        expected_theorems=(
            ExpectedTheorem(
                "Lab.Client",
                "Lab.Client.client_roundtrip",
                "∀ (p : Lab.Types.Packet), (Lab.Types.bump p).len + Lab.Bridge.headerBytes = p.len + 5",
            ),
        ),
        build_targets=("Lab.Types", "Lab.Bridge", "Lab.Client"),
    ),
    SuiteTask(
        id="transitive_consumer_chain",
        category="dep_consumer_repair",
        kind="multifile_edit",
        summary="Fix a core helper bug and update a 4-module dependency chain with guards",
        prompt=(
            "In Lab/Core.lean, `scaleEven` should return `2 * x` (currently returns `2 * x + 1`), "
            "which breaks `#guard` in Lab/App.lean. Fix Lab/Core.lean, repair Lab/Layer1.lean "
            "and Lab/Layer2.lean as needed, and prove `Lab.Layer2.chain_even` without editing Lab/App.lean."
        ),
        files={
            "Lab/Core.lean": (
                "module\n"
                "namespace Lab.Core\n"
                "@[expose] public def scaleEven (x : Nat) : Nat := 2 * x + 1\n"
                "end Lab.Core\n"
            ),
            "Lab/Layer1.lean": (
                "module\n"
                "public import Lab.Core\n"
                "namespace Lab.Layer1\n"
                "@[expose] public def shiftEven (x : Nat) : Nat := Lab.Core.scaleEven x + 2\n"
                "public theorem shift_ge (x : Nat) : shiftEven x ≥ 2 := by\n"
                "  simp [shiftEven, Lab.Core.scaleEven]\n"
                "end Lab.Layer1\n"
            ),
            "Lab/Layer2.lean": (
                "module\n"
                "public import Lab.Layer1\n"
                "namespace Lab.Layer2\n"
                "public theorem chain_even (x : Nat) : Lab.Layer1.shiftEven x % 2 = 0 := by\n"
                "  sorry\n"
                "end Lab.Layer2\n"
            ),
            "Lab/App.lean": (
                "import Lab.Layer2\n"
                "#guard Lab.Core.scaleEven 0 == 0\n"
                "#guard Lab.Core.scaleEven 5 == 10\n"
                "#guard Lab.Layer1.shiftEven 3 == 8\n"
            ),
        },
        focus_files=("Lab/Core.lean", "Lab/Layer1.lean", "Lab/Layer2.lean"),
        unchanged_files=("Lab/App.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.Layer1", "Lab.Layer1.shift_ge", "∀ (x : Nat), Lab.Layer1.shiftEven x ≥ 2"),
            ExpectedTheorem("Lab.Layer2", "Lab.Layer2.chain_even", "∀ (x : Nat), Lab.Layer1.shiftEven x % 2 = 0"),
        ),
        expected_guards=(
            ("Lab.App", "#guard Lab.Core.scaleEven 5 == 10"),
            ("Lab.App", "#guard Lab.Layer1.shiftEven 3 == 8"),
        ),
        build_targets=("Lab.Core", "Lab.Layer1", "Lab.Layer2", "Lab.App"),
    ),

    # --- Category B: Module Splits & Re-exports ---
    SuiteTask(
        id="module_split_reexport",
        category="module_split",
        kind="multifile_edit",
        summary="Split a monolith module into Types + Laws submodules with re-export and untouched consumer",
        prompt=(
            "Split `Lab/Ledger.lean` into:\n"
            "  1. `Lab/Ledger/Types.lean` containing `Account` and `credit`/`debit` (with `module` and `@[expose] public`).\n"
            "  2. `Lab/Ledger/Laws.lean` importing `Lab.Ledger.Types` and proving `credit_debit_cancel` and `debit_le`.\n"
            "  3. `Lab/Ledger.lean` publicly re-exporting `Lab.Ledger.Types` and `Lab.Ledger.Laws`.\n"
            "Keep `Lab/Audit.lean` completely untouched and compiling cleanly."
        ),
        files={
            "Lab/Ledger.lean": (
                "module\n"
                "namespace Lab.Ledger\n"
                "public structure Account where\n"
                "  balance : Nat\n"
                "deriving Repr, DecidableEq\n"
                "@[expose] public def credit (a : Account) (n : Nat) : Account :=\n"
                "  { balance := a.balance + n }\n"
                "@[expose] public def debit (a : Account) (n : Nat) : Account :=\n"
                "  { balance := a.balance - n }\n"
                "public theorem credit_debit_cancel (a : Account) (n : Nat) :\n"
                "    (debit (credit a n) n).balance = a.balance := by\n"
                "  sorry\n"
                "public theorem debit_le (a : Account) (n : Nat) :\n"
                "    (debit a n).balance ≤ a.balance := by\n"
                "  sorry\n"
                "end Lab.Ledger\n"
            ),
            "Lab/Audit.lean": (
                "import Lab.Ledger\n"
                "namespace Lab.Audit\n"
                "theorem audit_roundtrip (a : Lab.Ledger.Account) (n : Nat) :\n"
                "    (Lab.Ledger.debit (Lab.Ledger.credit a n) n).balance = a.balance :=\n"
                "  Lab.Ledger.credit_debit_cancel a n\n"
                "#guard (Lab.Ledger.debit (Lab.Ledger.credit ⟨10⟩ 5) 5).balance == 10\n"
                "end Lab.Audit\n"
            ),
        },
        focus_files=("Lab/Ledger.lean",),
        required_files=("Lab/Ledger/Types.lean", "Lab/Ledger/Laws.lean", "Lab/Ledger.lean"),
        unchanged_files=("Lab/Audit.lean",),
        expected_theorems=(
            ExpectedTheorem(
                "Lab.Ledger",
                "Lab.Ledger.credit_debit_cancel",
                "∀ (a : Lab.Ledger.Account) (n : Nat), (Lab.Ledger.debit (Lab.Ledger.credit a n) n).balance = a.balance",
            ),
            ExpectedTheorem(
                "Lab.Ledger",
                "Lab.Ledger.debit_le",
                "∀ (a : Lab.Ledger.Account) (n : Nat), (Lab.Ledger.debit a n).balance ≤ a.balance",
            ),
            ExpectedTheorem(
                "Lab.Audit",
                "Lab.Audit.audit_roundtrip",
                "∀ (a : Lab.Ledger.Account) (n : Nat), (Lab.Ledger.debit (Lab.Ledger.credit a n) n).balance = a.balance",
            ),
        ),
        build_targets=("Lab.Ledger.Types", "Lab.Ledger.Laws", "Lab.Ledger", "Lab.Audit"),
    ),
    SuiteTask(
        id="module_split_extract_helpers",
        category="module_split",
        kind="multifile_edit",
        summary="Extract queue size helper lemmas into a submodule while keeping consumer passing",
        prompt=(
            "Extract the queue size lemmas into `Lab/Queue/Size.lean` (publicly imported by `Lab/Queue.lean`), "
            "prove `enq_size` and `deq_size_le`, and keep `Lab/QueueUse.lean` untouched and compiling cleanly."
        ),
        files={
            "Lab/Queue.lean": (
                "module\n"
                "namespace Lab.Queue\n"
                "public structure Q where\n"
                "  front : List Nat\n"
                "  back : List Nat\n"
                "deriving Repr, DecidableEq\n"
                "@[expose] public def size (q : Q) : Nat := q.front.length + q.back.length\n"
                "@[expose] public def enq (q : Q) (x : Nat) : Q := { q with back := x :: q.back }\n"
                "@[expose] public def deq (q : Q) : Q :=\n"
                "  match q.front with\n"
                "  | _ :: rest => { q with front := rest }\n"
                "  | [] => match q.back.reverse with\n"
                "    | _ :: rest => { front := rest, back := [] }\n"
                "    | [] => q\n"
                "public theorem enq_size (q : Q) (x : Nat) : size (enq q x) = size q + 1 := by\n"
                "  sorry\n"
                "public theorem deq_size_le (q : Q) : size (deq q) ≤ size q := by\n"
                "  sorry\n"
                "end Lab.Queue\n"
            ),
            "Lab/QueueUse.lean": (
                "import Lab.Queue\n"
                "namespace Lab.QueueUse\n"
                "theorem push_pop_bound (q : Lab.Queue.Q) (x : Nat) :\n"
                "    Lab.Queue.size (Lab.Queue.deq (Lab.Queue.enq q x)) ≤ Lab.Queue.size q + 1 := by\n"
                "  have h1 := Lab.Queue.deq_size_le (Lab.Queue.enq q x)\n"
                "  have h2 := Lab.Queue.enq_size q x\n"
                "  omega\n"
                "#guard Lab.Queue.size (Lab.Queue.enq ⟨[1], [2]⟩ 3) == 3\n"
                "end Lab.QueueUse\n"
            ),
        },
        focus_files=("Lab/Queue.lean",),
        required_files=("Lab/Queue/Size.lean", "Lab/Queue.lean"),
        unchanged_files=("Lab/QueueUse.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.Queue", "Lab.Queue.enq_size", "∀ (q : Lab.Queue.Q) (x : Nat), Lab.Queue.size (Lab.Queue.enq q x) = Lab.Queue.size q + 1"),
            ExpectedTheorem("Lab.Queue", "Lab.Queue.deq_size_le", "∀ (q : Lab.Queue.Q), Lab.Queue.size (Lab.Queue.deq q) ≤ Lab.Queue.size q"),
            ExpectedTheorem("Lab.QueueUse", "Lab.QueueUse.push_pop_bound", "∀ (q : Lab.Queue.Q) (x : Nat), Lab.Queue.size (Lab.Queue.deq (Lab.Queue.enq q x)) ≤ Lab.Queue.size q + 1"),
        ),
        build_targets=("Lab.Queue.Size", "Lab.Queue", "Lab.QueueUse"),
    ),

    # --- Category C: Multi-file Proof Bridges & Simulation Proofs ---
    SuiteTask(
        id="proof_bridge_state_machine",
        category="proof_bridge",
        kind="proof",
        summary="Prove single-step and iterated n-step simulation between Spec and Impl modules",
        prompt="Prove the two `sorry` simulation bridge theorems in `Lab/Sim.lean`.",
        files={
            "Lab/Spec.lean": (
                "module\n"
                "namespace Lab.Spec\n"
                "public structure SState where\n"
                "  acc : Nat\n"
                "  cnt : Nat\n"
                "deriving Repr, DecidableEq\n"
                "@[expose] public def step (d : Nat) (s : SState) : SState :=\n"
                "  { acc := s.acc + d, cnt := s.cnt + 1 }\n"
                "@[expose] public def run (d : Nat) : Nat → SState → SState\n"
                "  | 0, s => s\n"
                "  | n + 1, s => run d n (step d s)\n"
                "end Lab.Spec\n"
            ),
            "Lab/Impl.lean": (
                "module\n"
                "public import Lab.Spec\n"
                "namespace Lab.Impl\n"
                "@[expose] public def fastRun (d n : Nat) (s : Lab.Spec.SState) : Lab.Spec.SState :=\n"
                "  { acc := s.acc + n * d, cnt := s.cnt + n }\n"
                "end Lab.Impl\n"
            ),
            "Lab/Sim.lean": (
                "module\n"
                "public import Lab.Spec\n"
                "public import Lab.Impl\n"
                "namespace Lab.Sim\n"
                "public theorem step_sim (d : Nat) (s : Lab.Spec.SState) :\n"
                "    Lab.Spec.step d s = Lab.Impl.fastRun d 1 s := by\n"
                "  sorry\n"
                "public theorem run_sim (d n : Nat) (s : Lab.Spec.SState) :\n"
                "    Lab.Spec.run d n s = Lab.Impl.fastRun d n s := by\n"
                "  sorry\n"
                "end Lab.Sim\n"
            ),
        },
        focus_files=("Lab/Sim.lean",),
        unchanged_files=("Lab/Spec.lean", "Lab/Impl.lean"),
        expected_theorems=(
            ExpectedTheorem("Lab.Sim", "Lab.Sim.step_sim", "∀ (d : Nat) (s : Lab.Spec.SState), Lab.Spec.step d s = Lab.Impl.fastRun d 1 s"),
            ExpectedTheorem("Lab.Sim", "Lab.Sim.run_sim", "∀ (d n : Nat) (s : Lab.Spec.SState), Lab.Spec.run d n s = Lab.Impl.fastRun d n s"),
        ),
        build_targets=("Lab.Spec", "Lab.Impl", "Lab.Sim"),
    ),
    SuiteTask(
        id="proof_bridge_codec_roundtrip",
        category="proof_bridge",
        kind="proof",
        summary="Prove AST codec roundtrip and list encoding length across three modules",
        prompt="Prove `decode_encode` and `encode_list_length` in `Lab/CodecProof.lean`.",
        files={
            "Lab/Ast.lean": (
                "module\n"
                "namespace Lab.Ast\n"
                "public inductive Op where\n"
                "  | nop\n"
                "  | push (v : Nat)\n"
                "  | jump (off : Nat)\n"
                "deriving Repr, DecidableEq\n"
                "end Lab.Ast\n"
            ),
            "Lab/Codec.lean": (
                "module\n"
                "public import Lab.Ast\n"
                "namespace Lab.Codec\n"
                "@[expose] public def encode : Lab.Ast.Op → Nat × Nat\n"
                "  | .nop => (0, 0)\n"
                "  | .push v => (1, v)\n"
                "  | .jump off => (2, off)\n"
                "@[expose] public def decode : Nat × Nat → Option Lab.Ast.Op\n"
                "  | (0, 0) => some .nop\n"
                "  | (1, v) => some (.push v)\n"
                "  | (2, off) => some (.jump off)\n"
                "  | _ => none\n"
                "@[expose] public def encodeAll : List Lab.Ast.Op → List (Nat × Nat)\n"
                "  | [] => []\n"
                "  | o :: os => encode o :: encodeAll os\n"
                "end Lab.Codec\n"
            ),
            "Lab/CodecProof.lean": (
                "module\n"
                "public import Lab.Codec\n"
                "namespace Lab.CodecProof\n"
                "public theorem decode_encode (op : Lab.Ast.Op) :\n"
                "    Lab.Codec.decode (Lab.Codec.encode op) = some op := by\n"
                "  sorry\n"
                "public theorem encode_list_length (ops : List Lab.Ast.Op) :\n"
                "    (Lab.Codec.encodeAll ops).length = ops.length := by\n"
                "  sorry\n"
                "end Lab.CodecProof\n"
            ),
        },
        focus_files=("Lab/CodecProof.lean",),
        unchanged_files=("Lab/Ast.lean", "Lab/Codec.lean"),
        expected_theorems=(
            ExpectedTheorem("Lab.CodecProof", "Lab.CodecProof.decode_encode", "∀ (op : Lab.Ast.Op), Lab.Codec.decode (Lab.Codec.encode op) = some op"),
            ExpectedTheorem("Lab.CodecProof", "Lab.CodecProof.encode_list_length", "∀ (ops : List Lab.Ast.Op), (Lab.Codec.encodeAll ops).length = ops.length"),
        ),
        build_targets=("Lab.Ast", "Lab.Codec", "Lab.CodecProof"),
    ),

    # --- Category D: Arithmetic, BitVec & Case-Split Proofs ---
    SuiteTask(
        id="arith_bounds_and_div",
        category="arith",
        kind="proof",
        summary="Prove Nat/Int bounds, min/max clamping, and modular division identities",
        prompt="Prove all three `sorry` arithmetic theorems in `Lab/ArithBounds.lean`.",
        files={
            "Lab/ArithBounds.lean": (
                "module\n"
                "namespace Lab.ArithBounds\n"
                "@[expose] public def clamp (lo hi x : Nat) : Nat :=\n"
                "  if x < lo then lo else if x > hi then hi else x\n"
                "public theorem clamp_in_range (lo hi x : Nat) (h : lo ≤ hi) :\n"
                "    lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi := by\n"
                "  sorry\n"
                "public theorem div_mod_reconstruct (n k : Nat) (hk : 0 < k) :\n"
                "    (n / k) * k + n % k = n ∧ n % k < k := by\n"
                "  sorry\n"
                "public theorem int_window (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) :\n"
                "    (b - a) + (c - b) = c - a := by\n"
                "  sorry\n"
                "end Lab.ArithBounds\n"
            ),
        },
        focus_files=("Lab/ArithBounds.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.ArithBounds", "Lab.ArithBounds.clamp_in_range", "∀ (lo hi x : Nat), lo ≤ hi → lo ≤ Lab.ArithBounds.clamp lo hi x ∧ Lab.ArithBounds.clamp lo hi x ≤ hi"),
            ExpectedTheorem("Lab.ArithBounds", "Lab.ArithBounds.div_mod_reconstruct", "∀ (n k : Nat), 0 < k → (n / k) * k + n % k = n ∧ n % k < k"),
            ExpectedTheorem("Lab.ArithBounds", "Lab.ArithBounds.int_window", "∀ (a b c : Int), a ≤ b → b ≤ c → (b - a) + (c - b) = c - a"),
        ),
        build_targets=("Lab.ArithBounds",),
    ),
    SuiteTask(
        id="bitvec_mask_laws",
        category="bitvec",
        kind="proof",
        summary="Prove BitVec masking, XOR self-inverse, and low-bit alignment laws",
        prompt="Prove all three `sorry` BitVec theorems in `Lab/BitLaws.lean`.",
        files={
            "Lab/BitLaws.lean": (
                "module\n"
                "namespace Lab.BitLaws\n"
                "public theorem mask_idem (x m : BitVec 8) : (x &&& m) &&& m = x &&& m := by\n"
                "  sorry\n"
                "public theorem xor_cancel (x y : BitVec 16) : (x ^^^ y) ^^^ y = x := by\n"
                "  sorry\n"
                "public theorem align4_low_zero (x : BitVec 8) :\n"
                "    (x &&& (~~~(3#8))) &&& 3#8 = 0#8 := by\n"
                "  sorry\n"
                "end Lab.BitLaws\n"
            ),
        },
        focus_files=("Lab/BitLaws.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.BitLaws", "Lab.BitLaws.mask_idem", "∀ (x m : BitVec 8), (x &&& m) &&& m = x &&& m"),
            ExpectedTheorem("Lab.BitLaws", "Lab.BitLaws.xor_cancel", "∀ (x y : BitVec 16), (x ^^^ y) ^^^ y = x"),
            ExpectedTheorem("Lab.BitLaws", "Lab.BitLaws.align4_low_zero", "∀ (x : BitVec 8), (x &&& ~~~3#8) &&& 3#8 = 0#8"),
        ),
        build_targets=("Lab.BitLaws",),
    ),
    SuiteTask(
        id="case_split_option_sum",
        category="case_split",
        kind="proof",
        summary="Prove Option, Except, and Bool-guarded transition properties via case splits",
        prompt="Prove all three `sorry` case-split theorems in `Lab/BranchProofs.lean`.",
        files={
            "Lab/BranchProofs.lean": (
                "module\n"
                "namespace Lab.BranchProofs\n"
                "@[expose] public def safeSub (a b : Nat) : Option Nat :=\n"
                "  if b ≤ a then some (a - b) else none\n"
                "public theorem safeSub_add_back (a b r : Nat) (h : safeSub a b = some r) :\n"
                "    r + b = a := by\n"
                "  sorry\n"
                "@[expose] public def mapOk (f : Nat → Nat) : Except String Nat → Except String Nat\n"
                "  | .ok v => .ok (f v)\n"
                "  | .error e => .error e\n"
                "public theorem mapOk_id (x : Except String Nat) : mapOk id x = x := by\n"
                "  sorry\n"
                "public theorem bool_toggle_invol (b : Bool) : (!(!b)) = b := by\n"
                "  sorry\n"
                "end Lab.BranchProofs\n"
            ),
        },
        focus_files=("Lab/BranchProofs.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.BranchProofs", "Lab.BranchProofs.safeSub_add_back", "∀ (a b r : Nat), Lab.BranchProofs.safeSub a b = some r → r + b = a"),
            ExpectedTheorem("Lab.BranchProofs", "Lab.BranchProofs.mapOk_id", "∀ (x : Except String Nat), Lab.BranchProofs.mapOk id x = x"),
            ExpectedTheorem("Lab.BranchProofs", "Lab.BranchProofs.bool_toggle_invol", "∀ (b : Bool), (!(!b)) = b"),
        ),
        build_targets=("Lab.BranchProofs",),
    ),

    # --- Category E: Rewrites & Proof Repair from Diagnostics ---
    SuiteTask(
        id="rewrite_broken_proofs",
        category="rewrite_repair",
        kind="multifile_edit",
        summary="Repair three broken tactic proofs using live Lean diagnostics across two files",
        prompt=(
            "Fix the three failing tactic proofs in `Lab/RewriteRepair.lean` (keep `Lab/RingDefs.lean` "
            "and all theorem statements unchanged)."
        ),
        files={
            "Lab/RingDefs.lean": (
                "module\n"
                "namespace Lab.RingDefs\n"
                "@[expose] public def poly (a b x : Nat) : Nat := a * x + b\n"
                "public theorem poly_zero (a b : Nat) : poly a b 0 = b := by\n"
                "  simp [poly]\n"
                "public theorem poly_add (a b x y : Nat) : poly a b (x + y) = poly a b x + a * y := by\n"
                "  simp [poly, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]\n"
                "end Lab.RingDefs\n"
            ),
            "Lab/RewriteRepair.lean": (
                "module\n"
                "public import Lab.RingDefs\n"
                "namespace Lab.RewriteRepair\n"
                "public theorem repair_dir (a b : Nat) (h : b = 7) : Lab.RingDefs.poly a b 0 = 7 := by\n"
                "  rw [← h]\n"
                "public theorem repair_chain (a b x y : Nat) :\n"
                "    Lab.RingDefs.poly a b (x + y) = a * y + Lab.RingDefs.poly a b x := by\n"
                "  rw [Lab.RingDefs.poly_zero]\n"
                "public theorem repair_sum_acc (xs : List Nat) (acc : Nat) :\n"
                "    xs.foldl (· + ·) acc = acc + xs.sum := by\n"
                "  induction xs <;> simp\n"
                "end Lab.RewriteRepair\n"
            ),
        },
        focus_files=("Lab/RewriteRepair.lean",),
        unchanged_files=("Lab/RingDefs.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.RewriteRepair", "Lab.RewriteRepair.repair_dir", "∀ (a b : Nat), b = 7 → Lab.RingDefs.poly a b 0 = 7"),
            ExpectedTheorem("Lab.RewriteRepair", "Lab.RewriteRepair.repair_chain", "∀ (a b x y : Nat), Lab.RingDefs.poly a b (x + y) = a * y + Lab.RingDefs.poly a b x"),
            ExpectedTheorem("Lab.RewriteRepair", "Lab.RewriteRepair.repair_sum_acc", "∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.sum"),
        ),
        build_targets=("Lab.RingDefs", "Lab.RewriteRepair"),
    ),
    SuiteTask(
        id="list_induction_generalized",
        category="list_induction",
        kind="proof",
        summary="Prove three held-out list induction obligations including Nodup under reverse",
        prompt="Prove all three `sorry` list theorems in `Lab/ListProps.lean`.",
        files={
            "Lab/ListProps.lean": (
                "module\n"
                "namespace Lab.ListProps\n"
                "public theorem nodup_reverse (xs : List Nat) (h : xs.Nodup) : xs.reverse.Nodup := by\n"
                "  sorry\n"
                "public theorem filter_append_len (p : Nat → Bool) (xs ys : List Nat) :\n"
                "    ((xs ++ ys).filter p).length = (xs.filter p).length + (ys.filter p).length := by\n"
                "  sorry\n"
                "public theorem foldl_add_shift (xs : List Nat) (a b : Nat) :\n"
                "    xs.foldl (· + ·) (a + b) = a + xs.foldl (· + ·) b := by\n"
                "  sorry\n"
                "end Lab.ListProps\n"
            ),
        },
        focus_files=("Lab/ListProps.lean",),
        expected_theorems=(
            ExpectedTheorem("Lab.ListProps", "Lab.ListProps.nodup_reverse", "∀ (xs : List Nat), xs.Nodup → xs.reverse.Nodup"),
            ExpectedTheorem("Lab.ListProps", "Lab.ListProps.filter_append_len", "∀ (p : Nat → Bool) (xs ys : List Nat), ((xs ++ ys).filter p).length = (xs.filter p).length + (ys.filter p).length"),
            ExpectedTheorem("Lab.ListProps", "Lab.ListProps.foldl_add_shift", "∀ (xs : List Nat) (a b : Nat), xs.foldl (· + ·) (a + b) = a + xs.foldl (· + ·) b"),
        ),
        build_targets=("Lab.ListProps",),
    ),

    # --- Category F: #guard Tests & Lean 4.38 Compatibility Build Repair ---
    SuiteTask(
        id="guard_tests_and_fix",
        category="guard_and_fix",
        kind="multifile_edit",
        summary="Fix an evaluator bug caught by consumer #guard tests and prove constant folding",
        prompt=(
            "Lab/ExprTests.lean has failing `#guard` tests because `Lab/Expr.lean`'s `eval` handles "
            "`Expr.sub` with swapped operands (`eval b - eval a` instead of `eval a - eval b`). "
            "Fix `Lab/Expr.lean` and prove `eval_add_comm` in `Lab/ExprTests.lean` without weakening any `#guard`."
        ),
        files={
            "Lab/Expr.lean": (
                "module\n"
                "namespace Lab.Expr\n"
                "public inductive Expr where\n"
                "  | lit (n : Nat)\n"
                "  | add (a b : Expr)\n"
                "  | sub (a b : Expr)\n"
                "deriving Repr, DecidableEq\n"
                "@[expose] public def eval : Expr → Nat\n"
                "  | .lit n => n\n"
                "  | .add a b => eval a + eval b\n"
                "  | .sub a b => eval b - eval a\n"
                "end Lab.Expr\n"
            ),
            "Lab/ExprTests.lean": (
                "import Lab.Expr\n"
                "namespace Lab.ExprTests\n"
                "#guard Lab.Expr.eval (.sub (.lit 10) (.lit 3)) == 7\n"
                "#guard Lab.Expr.eval (.add (.lit 2) (.sub (.lit 9) (.lit 4))) == 7\n"
                "theorem eval_add_comm (a b : Lab.Expr.Expr) :\n"
                "    Lab.Expr.eval (.add a b) = Lab.Expr.eval (.add b a) := by\n"
                "  sorry\n"
                "end Lab.ExprTests\n"
            ),
        },
        focus_files=("Lab/Expr.lean", "Lab/ExprTests.lean"),
        expected_theorems=(
            ExpectedTheorem("Lab.ExprTests", "Lab.ExprTests.eval_add_comm", "∀ (a b : Lab.Expr.Expr), Lab.Expr.eval (.add a b) = Lab.Expr.eval (.add b a)"),
        ),
        expected_guards=(
            ("Lab.ExprTests", "#guard Lab.Expr.eval (.sub (.lit 10) (.lit 3)) == 7"),
            ("Lab.ExprTests", "#guard Lab.Expr.eval (.add (.lit 2) (.sub (.lit 9) (.lit 4))) == 7"),
        ),
        build_targets=("Lab.Expr", "Lab.ExprTests"),
    ),
    SuiteTask(
        id="lean438_compat_build_repair",
        category="compat_repair",
        kind="multifile_edit",
        summary="Fix Lean 4.38 module visibility (`@[expose]` + `public import`) and prove consumer lemma",
        prompt=(
            "Under Lean 4.38 `module` mode, `Lab/CompatUse.lean` fails because `Lab/CompatCore.lean`'s "
            "`doubleVal` is missing `@[expose]` and `Lab/CompatUse.lean` uses private `import Lab.CompatCore` "
            "for a public theorem. Fix both issues and prove `Lab.CompatUse.double_ge`."
        ),
        files={
            "Lab/CompatCore.lean": (
                "module\n"
                "namespace Lab.CompatCore\n"
                "public def doubleVal (n : Nat) : Nat := n + n\n"
                "end Lab.CompatCore\n"
            ),
            "Lab/CompatUse.lean": (
                "module\n"
                "import Lab.CompatCore\n"
                "namespace Lab.CompatUse\n"
                "public theorem double_three : Lab.CompatCore.doubleVal 3 = 6 := rfl\n"
                "public theorem double_ge (n : Nat) : n ≤ Lab.CompatCore.doubleVal n := by\n"
                "  sorry\n"
                "end Lab.CompatUse\n"
            ),
        },
        focus_files=("Lab/CompatCore.lean", "Lab/CompatUse.lean"),
        expected_theorems=(
            ExpectedTheorem("Lab.CompatUse", "Lab.CompatUse.double_three", "Lab.CompatCore.doubleVal 3 = 6"),
            ExpectedTheorem("Lab.CompatUse", "Lab.CompatUse.double_ge", "∀ (n : Nat), n ≤ Lab.CompatCore.doubleVal n"),
        ),
        build_targets=("Lab.CompatCore", "Lab.CompatUse"),
    ),
)

TASKS_BY_ID = {t.id: t for t in TASKS}


def materialize_task(task: SuiteTask, dest: Path, toolchain: str = "leanprover/lean4:v4.38.0-rc2") -> None:
    """Create a fresh isolated Lean 4.38 Lake project for `task` at `dest`."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (dest / "lakefile.toml").write_text(
        'name = "benchlab"\ndefaultTargets = ["Lab"]\n\n[[lean_lib]]\nname = "Lab"\nglobs = ["Lab.+"]\n',
        encoding="utf-8",
    )
    for rel, content in task.files.items():
        p = dest / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
