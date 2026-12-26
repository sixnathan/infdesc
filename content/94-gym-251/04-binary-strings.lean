import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod


/-!
---
id: gym-251.binary-strings
title: All binary strings
difficulty: 1
tags: strings induction
needs: inductive-sets
---
-/

/-- `strings n` lists the binary strings of length `n`. -/
def strings : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (strings n).map (List.cons false) ++ (strings n).map (List.cons true)

/-- The list of all binary strings of length $n$, built by putting $0$ and then $1$ in front of each string of length $n - 1$, has $2^n$ entries. -/
theorem gym_251_binary_strings (n : ℕ) : (strings n).length = 2 ^ n := by
  hint (hidden := true) "Induct on `n`. The list for `n + 1` is two copies of the list for `n`, each with a symbol in front."
  hint (hidden := true) "In the step use `strings`, `List.length_append`, `List.length_map`, `ih` and `pow_succ`."
  hint (hidden := true) "Try `induction n with`, then `| zero => rfl` and `| succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [strings, List.length_append, List.length_map, List.length_map, ih, pow_succ]
    ring

/-!
# On paper
Induct on $n$. For $n = 0$ the list is $[\varepsilon]$, with $1 = 2^0$ entry. For the step, the list for $k + 1$ consists of $0w$ for each $w$ in the list for $k$, followed by $1w$ for each such $w$. Prefixing a symbol does not change the number of entries, so the length is $2^k + 2^k = 2^{k+1}$ by the induction hypothesis.
-/
