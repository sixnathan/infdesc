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
id: convergence.archimedes
title: The Archimedean property
new_theorems: exists_nat_gt Nat.cast_le
---

# Intro

To make $\frac{1}{n}$ small, `n` must be large. The fact that guarantees there are large enough
natural numbers is the **Archimedean property**: for every real number `x` there is a natural
number `N` with `x < N`.

* `exists_nat_gt x : ∃ N : ℕ, x < N`

Here `N : ℕ` appears inside a statement about reals, so Lean silently inserts a *cast*
`(N : ℝ)` (displayed as `↑N`). To move an inequality between naturals into the reals, use

* `Nat.cast_le : (m : ℝ) ≤ (n : ℝ) ↔ m ≤ n`, so `Nat.cast_le.mpr h` turns `h : m ≤ n` into
  `(m : ℝ) ≤ n`.

Here you will show that the terms `n` eventually exceed any given bound $\frac{1}{ε}$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- For every real $ε$ there is $N$ such that $n > \frac{1}{ε}$ for all $n \ge N$. -/
theorem convergence_archimedes (ε : ℝ) : ∃ N : ℕ, ∀ n ≥ N, 1 / ε < n := by
  hint "Which natural number would make a good `N`? Something has to be bigger than `1 / ε`."
  hint (hidden := true) "The Archimedean property gives one: `obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)`."
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  hint "Is this `N` good enough?"
  hint (hidden := true) "`use N`, then `intro n hn`."
  use N
  intro n hn
  hint "You know `{hN} : 1 / ε < N` in `ℝ`, but `{hn} : n ≥ N` lives in `ℕ`."
  hint (hidden := true) "Move `{hn}` to `ℝ` with `Nat.cast_le`."
  hint (hidden := true) "`have h : (N : ℝ) ≤ n := Nat.cast_le.mpr {hn}`"
  have h : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  hint "The goal now follows from two inequalities you have."
  hint (hidden := true) "`linarith`"
  linarith

/-!
# Conclusion

Notice that `ε` did not even need to be positive here (in Lean, `1 / 0 = 0`). Positivity of
`ε` matters in the next level, where we turn $\frac1ε < n$ into $\frac1n < ε$.
-/
