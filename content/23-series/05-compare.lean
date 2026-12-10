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
id: series.compare
title: Term-by-term comparison
new_theorems: Finset.sum_le_sum
---

# Intro

If each term of one series is at most the corresponding term of another, the same goes for the
partial sums: $a_k \le b_k$ for all $k$ implies $\sum_{k<n} a_k \le \sum_{k<n} b_k$.

* `Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i`

Applied to a goal `∑ i ∈ s, f i ≤ ∑ i ∈ s, g i`, it leaves the goal `∀ i ∈ s, f i ≤ g i`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $a_k \le b_k$ for all $k$, then $\sum_{k<n} a_k \le \sum_{k<n} b_k$. -/
theorem series_compare (a b : ℕ → ℝ) (h : ∀ k, a k ≤ b k) (n : ℕ) :
    partialSum a n ≤ partialSum b n := by
  hint "Once the sums are visible, which lemma compares two sums term by term?"
  hint (hidden := true) "`unfold partialSum`, then `apply Finset.sum_le_sum`."
  unfold partialSum
  apply Finset.sum_le_sum
  hint "The goal is a *for all* statement."
  hint (hidden := true) "Introduce the index and the (unused) membership proof: `intro k hk`."
  intro k hk
  hint "This is an instance of `{h}`."
  hint (hidden := true) "`exact {h} k`"
  exact h k

/-!
# Conclusion

This is the finite heart of the comparison test, the boss of this world.
-/
