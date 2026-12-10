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
id: series.geometric-sum
title: The geometric sum formula
new_theorems: eq_div_iff
blocked_theorems: geom_sum_eq
---

# Intro

Dividing the identity from the last level by $x - 1$ gives the familiar formula

$$\sum_{k=0}^{n-1} x^k = \frac{x^n - 1}{x - 1} \qquad (x \ne 1).$$

The previous level is given to you as the hypothesis `h`. To clear the division in the goal, use

* `eq_div_iff (hc : c ≠ 0) : a = b / c ↔ a * c = b`

and remember `sub_ne_zero : a - b ≠ 0 ↔ a ≠ b` (from the Convergence world).
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- For $x \ne 1$: $\sum_{k<n} x^k = \frac{x^n - 1}{x - 1}$. -/
theorem series_geometric_sum (x : ℝ) (hx : x ≠ 1) (n : ℕ)
    (h : partialSum (fun k => x ^ k) n * (x - 1) = x ^ n - 1) :
    partialSum (fun k => x ^ k) n = (x ^ n - 1) / (x - 1) := by
  hint "To clear the division you need to know the denominator is non-zero."
  hint (hidden := true) "`sub_ne_zero` turns `{hx}` into `x - 1 ≠ 0`."
  hint (hidden := true) "`have hx' : x - 1 ≠ 0 := sub_ne_zero.mpr {hx}`"
  have hx' : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  hint "Now clear the denominator in the goal."
  hint (hidden := true) "`rw [eq_div_iff {hx'}]`"
  rw [eq_div_iff hx']
  hint (hidden := true) "The goal is now exactly `{h}`."
  exact h

/-!
# Conclusion

For $x = \frac12$ this gives $\sum_{k<n} 2^{-k} = 2 - 2\cdot\left(\frac12\right)^n$, which is the
partial sum you will meet next.
-/
