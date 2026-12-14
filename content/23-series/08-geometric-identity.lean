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

To rewrite *every term* of a sum, rewrite the function being summed: prove an equation between
functions, then rewrite with it. `funext i` (Functions world) reduces `f = g` to `f i = g i`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\bigl(\sum_{k<n} x^k\bigr)(x - 1) = x^n - 1$. -/
theorem series_geometric_identity (x : ℝ) (n : ℕ) :
    partialSum (fun k => x ^ k) n * (x - 1) = x ^ n - 1 := by
  hint "Can you write a single term `x ^ k * (x - 1)` as a difference?"
  hint (hidden := true) "It is `x ^ (k + 1) - x ^ k`. Move `x - 1` inside first."
  hint (hidden := true) "Try `unfold partialSum`, then `rw [Finset.sum_mul]`."
  unfold partialSum
  rw [Finset.sum_mul]
  hint "Now rewrite every term as a difference of consecutive powers."
  hint (hidden := true) "State the identity between functions; prove it by `funext k`, `ring`."
  hint (hidden := true) "Try `have hfun : (fun k => x ^ k * (x - 1)) = (fun k => x ^ (k + 1) - x ^ k) := by`, then `funext k` and `ring`."
  have hfun : (fun k => x ^ k * (x - 1)) = (fun k => x ^ (k + 1) - x ^ k) := by
    funext k
    ring
  hint "Use `{hfun}` on the goal."
  hint (hidden := true) "Try `rw [{hfun}]`."
  rw [hfun]
  hint "Now the sum telescopes."
  hint (hidden := true) "Try `rw [Finset.sum_range_sub]`."
  rw [Finset.sum_range_sub]
  hint (hidden := true) "`x ^ 0` is `1`. Try `ring`."
  ring

/-!
# Conclusion

No induction was needed: the telescoping lemma did the bookkeeping.

# On paper
Multiplying each term by $x - 1$,
$$(\sum_{k=0}^{n-1} x^k)(x - 1) = \sum_{k=0}^{n-1} x^k(x - 1) = \sum_{k=0}^{n-1} (x^{k+1} - x^k).$$
This sum telescopes, so it equals $x^n - x^0 = x^n - 1$.
-/
