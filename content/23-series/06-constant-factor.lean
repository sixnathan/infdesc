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
id: series.constant-factor
title: Pulling out a constant
new_theorems: Finset.sum_mul
---

# Intro

A constant factor can be pulled out of a finite sum (distributivity, `n` times over):

$$\sum_{k<n} a_k\,c = \Bigl(\sum_{k<n} a_k\Bigr) c.$$

* `Finset.sum_mul s f c : (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c`

Note the direction: in the lemma the constant is *outside* on the left-hand side. Recall that
`rw [← h]` rewrites from right to left.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} a_k\,c = \bigl(\sum_{k<n} a_k\bigr)c$. -/
theorem series_constant_factor (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    partialSum (fun k => a k * c) n = partialSum a n * c := by
  hint "Make the sums visible first."
  hint (hidden := true) "`unfold partialSum`"
  unfold partialSum
  hint "The two sides differ only in where `c` sits. Use `Finset.sum_mul` in one direction or the
  other."
  hint (hidden := true) "`rw [Finset.sum_mul]` pushes the `c` on the right-hand side into the sum."
  rw [Finset.sum_mul]

/-!
# Conclusion

As before, `rw` finished with `rfl`: both sides became the same sum.
-/
