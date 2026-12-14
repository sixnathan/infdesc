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
id: peano.plus-eq-add
title: It was addition all along
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp
---

# Intro

Lean's own `+` on `ℕ` is defined by the same recursion as `plus`, so the two should agree.

When both sides of a goal are equal *by definition*, as in `a = a + 0`, `rfl` closes it: it
unfolds definitions until the sides match.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

/-- The recursive `plus` agrees with Lean's addition on `ℕ`. -/
theorem Peano.plus_eq_add (m n : ℕ) : plus m n = m + n := by
  hint "Both additions recurse on their second argument."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Simplify the left side with an equation for `plus`."
    hint (hidden := true) "After `plus_zero`, `m = m + 0` holds by definition."
    hint (hidden := true) "Try `rw [plus_zero]` and then `rfl`."
    rw [plus_zero]
    rfl
  | succ k ih =>
    hint "Unwind the left side and use the induction hypothesis."
    hint (hidden := true) "What remains after `plus_succ` and `ih` holds by definition."
    hint (hidden := true) "Try `rw [plus_succ, ih]` and then `rfl`."
    rw [plus_succ, ih]
    rfl

/-!
# Conclusion

So Lean's `+` is Peano's addition. From the next world on, `+`, `*` and `ring` are yours: their laws rest on proofs like these.

# On paper

Write $\mathrm{plus}$ for the recursively defined addition, so $\mathrm{plus}(m, 0) = m$ and $\mathrm{plus}(m, n + 1) = \mathrm{plus}(m, n) + 1$. Fix $m$ and use induction on $n$ to show $\mathrm{plus}(m, n) = m + n$.

Base case: $\mathrm{plus}(m, 0) = m = m + 0$.

Induction step: suppose $\mathrm{plus}(m, k) = m + k$. Then
$$\mathrm{plus}(m, k + 1) = \mathrm{plus}(m, k) + 1 = (m + k) + 1 = m + (k + 1),$$
the last step by associativity of the usual addition.
-/
