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

**Scratch work.** Partial fractions: $\frac{1}{(k+1)(k+2)} = \frac{1}{k+1} - \frac{1}{k+2}$.
With $f(k) = \frac{1}{k+1}$ this is $f(k) - f(k+1)$, so the sum telescopes to
$f(0) - f(n) = 1 - \frac{1}{n+1}$.

**Lean details.**

* Rewrite the summand as in *Rewriting every term*: an equation `hfun` between functions, proved
  after `funext k`, then `rw [hfun]` (before unfolding `partialSum`).
* `Finset.sum_range_sub'` must recognise `f (k + 1)`; with `f k = 1 / ((k : ℝ) + 1)` that is
  `1 / (((k + 1 : ℕ) : ℝ) + 1)`, with a cast of `k + 1`. So state the new summand in exactly
  that form.
* To prove it, `norm_num` first rewrites the cast `((k + 1 : ℕ) : ℝ)` as `(k : ℝ) + 1`; then
  `field_simp` and `ring` (from the Inequalities world: `field_simp` clears the denominators,
  which it knows are positive).
* After telescoping, `norm_num` cleans up `f 0` and `f n`. When the function is not obvious from
  the goal, tell the lemma what it is: `rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} \frac{1}{(k+1)(k+2)} = 1 - \frac{1}{n+1}$. -/
theorem series_telescoping_example (n : ℕ) :
    partialSum (fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) n = 1 - 1 / ((n : ℝ) + 1) := by
  hint "Begin with the term-wise identity:
  `have hfun : (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by`"
  have hfun : (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      = (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
    hint (hidden := true) "`funext k`, then `norm_num`, `field_simp`, `ring`."
    funext k
    norm_num
    field_simp
    ring
  hint "Now `rw [{hfun}]` and `unfold partialSum`."
  rw [hfun]
  unfold partialSum
  hint "Telescope: `rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]`."
  rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]
  hint (hidden := true) "`norm_num` tidies up."
  norm_num

/-!
# Conclusion

Since $\frac{1}{n+1} \to 0$, the partial sums tend to $1$: the series sums to exactly $1$.
-/
