"""Independent implementations inspired by Init.Data.List and Init.Data.Nat."""
TASKS = {
"map_append": ("""def transform (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: transform f xs
theorem target (f : Nat → Nat) (xs ys : List Nat) :
    transform f (xs ++ ys) = transform f xs ++ transform f ys""",
    "induction xs <;> simp_all [transform]"),
"count_bound": ("""def keepCount (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + keepCount p xs
theorem target (p : Nat → Bool) (xs : List Nat) : keepCount p xs ≤ xs.length""",
    """induction xs with
| nil => exact Nat.le_refl 0
| cons a xs ih =>
  simp only [keepCount, List.length_cons]
  split <;> omega"""),
"reverse_acc": ("""def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)
theorem target (xs acc : List Nat) : revAcc xs acc = xs.reverse ++ acc""",
    "induction xs generalizing acc <;> simp_all [revAcc]"),
"fold_append": ("""def total : List Nat → Nat → Nat
  | [], n => n
  | x :: xs, n => total xs (n + x)
theorem target (xs ys : List Nat) (n : Nat) :
    total (xs ++ ys) n = total ys (total xs n)""",
    "induction xs generalizing n <;> simp_all [total]"),
"sub_cancel": ("""theorem target (a b c : Nat) (h : c ≤ b) :
    a + (b - c) + c = a + b""", "omega"),
"prefix_suffix": ("""theorem target (xs ys : List Nat) (i : Nat) :
    (xs.take i ++ xs.drop i ++ ys).reverse = ys.reverse ++ xs.reverse""", "simp"),
}

def source(name, proof="skip"):
    return "import Std\n" + TASKS[name][0] + " := by\n  " + proof.replace("\n", "\n  ") + "\n"
