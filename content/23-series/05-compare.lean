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
goal_form: intro h n
---

# Intro

If $a_k \le b_k$ term by term, the same holds for the partial sums.

`Finset.sum_le_sum` says so: it reduces `∑ i ∈ s, f i ≤ ∑ i ∈ s, g i` to `∀ i ∈ s, f i ≤ g i`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $a_k \le b_k$ for all $k$, then $\sum_{k<n} a_k \le \sum_{k<n} b_k$. -/
theorem series_compare (a b : ℕ → ℝ) :
    (∀ k, a k ≤ b k) → ∀ n : ℕ, partialSum a n ≤ partialSum b n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h n`."
  intro h n
  hint "Once the sums are visible, which lemma compares them term by term?"
  hint (hidden := true) "Try `unfold partialSum`, then `apply Finset.sum_le_sum`."
  unfold partialSum
  apply Finset.sum_le_sum
  hint "The goal is a *for all* statement."
  hint (hidden := true) "`hk` goes unused. Try `intro k hk`."
  intro k hk
  hint "This is an instance of `{h}`."
  hint (hidden := true) "Try `exact {h} k`."
  exact h k

/-!
# Conclusion

This is the finite heart of the comparison test, the last level of this world.

# On paper
Each term satisfies $a_k \le b_k$, and a sum of inequalities is an inequality between the sums. Formally, by induction on $n$: for $n = 0$ both sums are $0$; and if $\sum_{k<n} a_k \le \sum_{k<n} b_k$, then adding $a_n \le b_n$ gives $\sum_{k<n+1} a_k \le \sum_{k<n+1} b_k$.
-/
