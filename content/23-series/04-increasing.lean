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
id: series.increasing
title: Non-negative terms
---

# Intro

If every term is non-negative, then adding a term can only make the partial sum bigger:
$s_n \le s_{n+1}$. The partial sums form an **increasing** sequence.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $a_k \ge 0$ for all $k$, then $s_n \le s_{n+1}$. -/
theorem series_increasing (a : ℕ → ℝ) (h : ∀ k, 0 ≤ a k) (n : ℕ) :
    partialSum a n ≤ partialSum a (n + 1) := by
  hint "How does `partialSum a (n + 1)` relate to `partialSum a n`?"
  hint (hidden := true) "It is `a n + partialSum a n`, as in the level *One more term*."
  hint (hidden := true) "`unfold partialSum` and `rw [Finset.sum_range_succ_comm]`."
  unfold partialSum
  rw [Finset.sum_range_succ_comm]
  hint "Which fact about `a n` makes the goal true?"
  hint (hidden := true) "You need `0 ≤ a n`: `have := {h} n`."
  have := h n
  hint (hidden := true) "`linarith`"
  linarith

/-!
# Conclusion

Increasing sequences are special: as you will see at the end of this world, such a sequence
converges as soon as it is bounded above.
-/
