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
goal_form: intro h n
---

# Intro

With non-negative terms, each new term can only raise the partial sum: $s_n \le s_{n+1}$. The
partial sums are *increasing*.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $a_k \ge 0$ for all $k$, then $s_n \le s_{n+1}$. -/
theorem series_increasing (a : ℕ → ℝ) :
    (∀ k, 0 ≤ a k) → ∀ n : ℕ, partialSum a n ≤ partialSum a (n + 1) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h n`."
  intro h n
  hint "How does `partialSum a (n + 1)` relate to `partialSum a n`?"
  hint (hidden := true) "It is `a n + partialSum a n`, as in *One more term*."
  hint (hidden := true) "Try `unfold partialSum` and `rw [Finset.sum_range_succ_comm]`."
  unfold partialSum
  rw [Finset.sum_range_succ_comm]
  hint "Which fact about `a n` makes the goal true?"
  hint (hidden := true) "Try `have := {h} n`."
  have := h n
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

Increasing sequences are special: one that is bounded above always converges.

# On paper
By the previous level, $s_{n+1} = a_n + s_n$. Since $a_n \ge 0$ by hypothesis, $s_{n+1} = s_n + a_n \ge s_n$.
-/
