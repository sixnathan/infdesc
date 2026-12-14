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

In a sum of consecutive differences everything cancels but the ends, like a collapsing telescope:

$$\sum_{k<n} \bigl(f(k+1) - f(k)\bigr) = f(n) - f(0).$$

`Finset.sum_range_sub f n` states this; `Finset.sum_range_sub'` has each difference the other
way round.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} \bigl(f(k+1) - f(k)\bigr) = f(n) - f(0)$. -/
theorem series_telescoping (f : ℕ → ℝ) (n : ℕ) :
    partialSum (fun k => f (k + 1) - f k) n = f n - f 0 := by
  hint "Make the sum visible first."
  hint (hidden := true) "Try `unfold partialSum`."
  unfold partialSum
  hint "Which of the two lemmas has the subtraction in the right order?"
  hint (hidden := true) "Try `rw [Finset.sum_range_sub]`."
  rw [Finset.sum_range_sub]

/-!
# Conclusion

Telescoping gives exact closed forms. The trick is to spot each term as a difference
$f(k+1) - f(k)$.

# On paper
By induction on $n$. For $n = 0$ the sum is empty, and $f(0) - f(0) = 0$. If the identity holds for $n$, then adding the term with $k = n$ gives
$$\sum_{k=0}^{n} (f(k+1) - f(k)) = (f(n) - f(0)) + (f(n+1) - f(n)) = f(n+1) - f(0).$$
-/
