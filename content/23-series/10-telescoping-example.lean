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

$\displaystyle\sum_{k<n} \frac{1}{(k+1)(k+2)} = \frac{1}{1\cdot 2} + \frac{1}{2\cdot 3} + \cdots$

**Careful.** For `k : ℕ`, `((k + 1 : ℕ) : ℝ)` and `(k : ℝ) + 1` are equal but look different to
`rw`; `norm_num` turns the first into the second. If Lean can't tell which `f` a lemma means,
supply it:

```
rw [Finset.sum_range_sub' (fun k => g k)]
```
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} \frac{1}{(k+1)(k+2)} = 1 - \frac{1}{n+1}$. -/
theorem series_telescoping_example (n : ℕ) :
    partialSum (fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) n = 1 - 1 / ((n : ℝ) + 1) := by
  hint "Can you split `1 / ((k + 1) * (k + 2))` into two simpler fractions?"
  hint (hidden := true) "`1 / (k + 1) - 1 / (k + 2)` telescopes. Rewrite terms before unfolding."
  hint (hidden := true) "Try `have hfun : (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by`."
  have hfun : (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      = (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
    hint "Compare at each `k`, remove the cast, then clear denominators."
    hint (hidden := true) "Try `funext k`, then `norm_num`, `field_simp`, `ring`."
    funext k
    norm_num
    field_simp
    ring
  hint "Use `{hfun}`, then look at the sum."
  hint (hidden := true) "Try `rw [{hfun}]` and `unfold partialSum`."
  rw [hfun]
  unfold partialSum
  hint "The sum telescopes. Lean may need to be told which `f`."
  hint (hidden := true) "Try `rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]`."
  rw [Finset.sum_range_sub' (fun k => 1 / ((k : ℝ) + 1))]
  hint "What is left is arithmetic."
  hint (hidden := true) "Try `norm_num`."
  norm_num

/-!
# Conclusion

Since $\frac{1}{n+1} \to 0$, the series sums to exactly $1$.

# On paper
For each $k$, $\frac{1}{k+1} - \frac{1}{k+2} = \frac{(k+2) - (k+1)}{(k+1)(k+2)} = \frac{1}{(k+1)(k+2)}$. So with $f(k) = \frac{1}{k+1}$, every term is $f(k) - f(k+1)$, and the sum telescopes:
$$\sum_{k=0}^{n-1} \frac{1}{(k+1)(k+2)} = f(0) - f(n) = 1 - \frac{1}{n+1}.$$
-/
