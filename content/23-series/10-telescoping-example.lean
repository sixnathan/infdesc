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
id: series.telescoping-example
title: A telescoping series
---

# Intro

Consider $\displaystyle\sum_{k<n} \frac{1}{(k+1)(k+2)} = \frac{1}{1\cdot 2} + \frac{1}{2\cdot 3} + \cdots$.

A Lean detail about casts: for `k : ℕ`, `((k + 1 : ℕ) : ℝ)` (the cast of `k + 1`) and
`(k : ℝ) + 1` are equal but not syntactically the same, so a lemma looking for one will not find
the other. `norm_num` rewrites the first into the second. When Lean cannot work out which
function `f` a lemma such as `Finset.sum_range_sub'` is about, you can supply it explicitly:
`rw [Finset.sum_range_sub' (fun k => g k)]`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} \frac{1}{(k+1)(k+2)} = 1 - \frac{1}{n+1}$. -/
theorem series_telescoping_example (n : ℕ) :
    partialSum (fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) n = 1 - 1 / ((n : ℝ) + 1) := by
  hint "Scratch work first: can you split `1 / ((k + 1) * (k + 2))` into a difference of two
  simpler fractions?"
  hint (hidden := true) "Partial fractions: `1 / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2)`.
  With `f k = 1 / (k + 1)` this is `f k - f (k + 1)`, so the sum telescopes to `f 0 - f n`.
  Rewrite every term as in *Rewriting every term*, before unfolding `partialSum`."
  hint (hidden := true) "`Finset.sum_range_sub'` must recognise `f (k + 1)`, which is
  `1 / (((k + 1 : ℕ) : ℝ) + 1)` with a cast of `k + 1`. State
  `have hfun : (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by`"
  have hfun : (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      = (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
    hint "Compare the functions at each `k`, get rid of the cast, then clear denominators."
    hint (hidden := true) "`funext k`, then `norm_num`, `field_simp`, `ring`."
    funext k
    norm_num
    field_simp
    ring
  hint "Use `{hfun}`, then look at the sum."
  hint (hidden := true) "`rw [{hfun}]` and `unfold partialSum`."
  rw [hfun]
  unfold partialSum
  hint "The sum telescopes. Lean may need to be told which function `f` it is about."
  hint (hidden := true) "`rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]`"
  rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]
  hint "What is left is arithmetic."
  hint (hidden := true) "`norm_num` tidies up."
  norm_num

/-!
# Conclusion

Since $\frac{1}{n+1} \to 0$, the partial sums tend to $1$: the series sums to exactly $1$.
-/
