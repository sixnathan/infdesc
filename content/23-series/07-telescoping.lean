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
id: series.telescoping
title: Telescoping sums
new_theorems: Finset.sum_range_sub Finset.sum_range_sub'
---

# Intro

In a sum of differences of consecutive values, everything cancels except the ends:

$$\sum_{k=0}^{n-1} \bigl(f(k+1) - f(k)\bigr) = \bigl(f(1) - f(0)\bigr) + \bigl(f(2) - f(1)\bigr) + \cdots + \bigl(f(n) - f(n-1)\bigr) = f(n) - f(0).$$

Like a collapsing telescope. Mathlib has both orders of subtraction:

* `Finset.sum_range_sub f n : ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0`
* `Finset.sum_range_sub' f n : ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n`
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} \bigl(f(k+1) - f(k)\bigr) = f(n) - f(0)$. -/
theorem series_telescoping (f : ℕ → ℝ) (n : ℕ) :
    partialSum (fun k => f (k + 1) - f k) n = f n - f 0 := by
  hint "Make the sum visible first."
  hint (hidden := true) "`unfold partialSum`"
  unfold partialSum
  hint "Which of the two lemmas has the subtraction in the right order?"
  hint (hidden := true) "`rw [Finset.sum_range_sub]`"
  rw [Finset.sum_range_sub]

/-!
# Conclusion

Telescoping is the main way to find exact closed forms for partial sums. The trick is spotting
that each term is a difference $f(k+1) - f(k)$ — next level shows how to arrange that.
-/
