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
goal_form: intro hsum
---

# Intro

An infinite sum at last. By the geometric sum formula, given as `hsum`, the partial sums are
$s_n = 2 - 2\left(\frac12\right)^n$. New lemmas:

```
exists_pow_lt_of_lt_one (ha : 0 < a) (hb : b < 1) : ∃ n : ℕ, b ^ n < a
pow_le_pow_of_le_one (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (hmn : m ≤ n) : a ^ n ≤ a ^ m
```

> `abs_lt : |a| < b ↔ -b < a ∧ a < b` comes from the Inequalities world.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k=0}^\infty \left(\frac12\right)^k = 2$. -/
theorem series_geometric_series :
    (∀ n, partialSum (fun k => (1 / 2 : ℝ) ^ k) n = 2 - 2 * (1 / 2) ^ n) → ConvergesTo (partialSum (fun k => (1 / 2 : ℝ) ^ k)) 2 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hsum`."
  intro hsum
  hint "By `hsum`, `|s n - 2| = 2 * (1 / 2) ^ n`. How large must `n` be?"
  hint (hidden := true) "Aim for `(1 / 2) ^ N < ε / 2`. Try `intro ε hε`."
  intro ε hε
  hint "Find `N` with `(1 / 2) ^ N < ε / 2`."
  hint (hidden := true) "Use `exists_pow_lt_of_lt_one`."
  hint (hidden := true) "Try `obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)`."
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  hint (hidden := true) "Try `use N`, then `intro n hn`."
  use N
  intro n hn
  hint "Replace the partial sum by something you can compute with."
  hint (hidden := true) "Try `rw [{hsum} n]`."
  rw [hsum n]
  hint "You know `(1 / 2) ^ N`; the goal has `(1 / 2) ^ n` with `n ≥ N`."
  hint (hidden := true) "Later powers are smaller: `pow_le_pow_of_le_one`."
  hint (hidden := true) "Try `have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) {hn}`."
  have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  hint "The bars give two inequalities. What does the lower one need?"
  hint (hidden := true) "Try `have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity`."
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  hint (hidden := true) "Try `rw [abs_lt]`, `constructor`, then `linarith` twice."
  rw [abs_lt]
  constructor
  · linarith
  · linarith

/-!
# Conclusion

The same identity, with $|x|^n \to 0$, gives $\sum x^k = \frac{1}{1-x}$ for every $|x| < 1$. For $|x| \ge 1$ the terms do not
tend to $0$, and the series diverges.

# On paper
Let $\varepsilon > 0$. Since $0 < \frac12 < 1$, the powers $\left(\frac12\right)^N$ become arbitrarily small, so there is $N$ with $\left(\frac12\right)^N < \frac\varepsilon2$. Let $n \ge N$. Then $0 < \left(\frac12\right)^n \le \left(\frac12\right)^N$, and $s_n = 2 - 2\left(\frac12\right)^n$, so
$$|s_n - 2| = 2\left(\tfrac12\right)^n \le 2\left(\tfrac12\right)^N < \varepsilon.$$
Hence $s_n \to 2$.
-/
