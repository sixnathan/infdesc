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
id: series.geometric-series
title: The geometric series
new_theorems: exists_pow_lt_of_lt_one pow_le_pow_of_le_one
---

# Intro

Now an infinite sum: $\displaystyle\sum_{k=0}^{\infty} \left(\tfrac12\right)^k = 2$.

By the geometric sum formula, the partial sums are $s_n = 2 - 2\left(\frac12\right)^n$ (given to
you as `hsum`). So $|s_n - 2| = 2\left(\frac12\right)^n$, which we must make less than $ε$.

**Informal proof.** Let $ε > 0$. Powers of $\frac12$ get arbitrarily small, so pick $N$ with
$\left(\frac12\right)^N < \frac ε2$. For $n \ge N$, $\left(\frac12\right)^n \le \left(\frac12\right)^N$,
so $|s_n - 2| = 2\left(\frac12\right)^n < ε$.

Lemmas:

* `exists_pow_lt_of_lt_one (ha : 0 < a) (hb : b < 1) : ∃ n : ℕ, b ^ n < a`
* `pow_le_pow_of_le_one (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (hmn : m ≤ n) : a ^ n ≤ a ^ m`
* `abs_lt : |a| < b ↔ -b < a ∧ a < b` (from the Inequalities world)
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k=0}^\infty \left(\frac12\right)^k = 2$. -/
theorem series_geometric_series
    (hsum : ∀ n, partialSum (fun k => (1 / 2 : ℝ) ^ k) n = 2 - 2 * (1 / 2) ^ n) :
    ConvergesTo (partialSum (fun k => (1 / 2 : ℝ) ^ k)) 2 := by
  intro ε hε
  hint "Find `N` with `(1 / 2) ^ N < ε / 2`:
  `obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)`."
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  use N
  intro n hn
  hint "Replace the partial sum by its closed form: `rw [{hsum} n]`."
  rw [hsum n]
  hint "Later powers are smaller:
  `have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) {hn}`."
  have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  hint "You also need `0 < (1 / 2) ^ n` for the lower bound (`positivity`)."
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  hint (hidden := true) "`rw [abs_lt]`, `constructor`, and `linarith` twice."
  rw [abs_lt]
  constructor
  · linarith
  · linarith

/-!
# Conclusion

The same argument shows $\sum x^k = \frac{1}{1-x}$ whenever $|x| < 1$. For $|x| \ge 1$ the terms do
not even tend to $0$, and the series diverges.
-/
