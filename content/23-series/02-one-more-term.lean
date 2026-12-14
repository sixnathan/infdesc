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
id: series.one-more-term
title: One more term
new_theorems: Finset.sum_range_succ_comm
---

# Intro

Going from `n` to `n + 1` terms adds exactly `a n`: $s_{n+1} = a_n + s_n$.

`Finset.sum_range_succ_comm` splits the last term off `∑ k ∈ Finset.range (n + 1), f k` and writes it first.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $s_{n+1} = a_n + s_n$. -/
theorem series_one_more_term (a : ℕ → ℝ) (n : ℕ) : partialSum a (n + 1) = a n + partialSum a n := by
  hint "First make the sums visible."
  hint (hidden := true) "Try `unfold partialSum`."
  unfold partialSum
  hint "The left side has one more term. Peel it off."
  hint (hidden := true) "Try `rw [Finset.sum_range_succ_comm]`."
  rw [Finset.sum_range_succ_comm]

/-!
# Conclusion

With the empty sum, this describes partial sums recursively, the way induction likes them.

# On paper
The indices $k < n + 1$ are the indices $k < n$ together with $k = n$. Splitting off the term with $k = n$,
$$s_{n+1} = \sum_{k=0}^{n} a_k = a_n + \sum_{k=0}^{n-1} a_k = a_n + s_n.$$
-/
