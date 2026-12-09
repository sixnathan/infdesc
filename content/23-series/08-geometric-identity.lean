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
id: series.geometric-identity
title: Rewriting every term
blocked_theorems: geom_sum_mul geom_sum_mul_neg
---

# Intro

Here is a surprise: the geometric sum telescopes once it is multiplied by $x - 1$, because

$$x^k\,(x - 1) = x^{k+1} - x^k.$$

So $\Bigl(\sum_{k<n} x^k\Bigr)(x - 1) = \sum_{k<n} (x^{k+1} - x^k) = x^n - 1$.

To rewrite *every term* of a sum, rewrite the function being summed. Two functions are equal
when they agree at every input; the tactic `funext k` (from the Functions world) reduces a goal
`f = g` between functions to `f k = g k` for an arbitrary `k`.

The pattern is: prove `hfun : (fun k => old term) = (fun k => new term)` with `have`, `funext k`
and `ring`; then `rw [hfun]`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\bigl(\sum_{k<n} x^k\bigr)(x - 1) = x^n - 1$. -/
theorem series_geometric_identity (x : ℝ) (n : ℕ) :
    partialSum (fun k => x ^ k) n * (x - 1) = x ^ n - 1 := by
  hint "`unfold partialSum`, then move the factor `x - 1` into the sum with `rw [Finset.sum_mul]`."
  unfold partialSum
  rw [Finset.sum_mul]
  hint "Now state the term-wise identity as an equation between functions:
  `have hfun : (fun k => x ^ k * (x - 1)) = (fun k => x ^ (k + 1) - x ^ k) := by`
  and prove it on the next lines (`funext k`, then `ring`)."
  have hfun : (fun k => x ^ k * (x - 1)) = (fun k => x ^ (k + 1) - x ^ k) := by
    funext k
    ring
  hint "Rewrite every term: `rw [{hfun}]`."
  rw [hfun]
  hint "Now it telescopes: `rw [Finset.sum_range_sub]`."
  rw [Finset.sum_range_sub]
  hint (hidden := true) "`x ^ 0` is `1`; `ring` (or `norm_num`) finishes."
  ring

/-!
# Conclusion

Notice that no induction was needed: the telescoping lemma did the bookkeeping.

The same `funext` trick rewrites the terms of any sum.
-/
