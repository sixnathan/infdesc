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
id: convergence.shrinking
title: Shrinking fractions
new_theorems: div_lt_iff₀
disabled_tactics: nlinarith
goal_form: intro hN hn
---

# Intro

The scratch work behind $\frac{1}{n+1} \to 0$. To multiply out a positive denominator,
`div_lt_iff₀` turns `a / c < b` into `a < b * c`, given a proof of `0 < c`. A side condition can go inline as
`(by positivity)`.

> `gcongr` (Inequalities world) reduces `a * c ≤ b * c` to `a ≤ b`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $ε > 0$ and $\frac{1}{ε} < N \le n$, then $\frac{1}{n+1} < ε$. -/
theorem convergence_shrinking (ε : ℝ) (N n : ℕ) (hε : 0 < ε) :
    1 / ε < N → N ≤ n → 1 / ((n : ℝ) + 1) < ε := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hN hn`."
  intro hN hn
  hint "Plan on paper: multiply out the denominators in `{hN}` and the goal."
  hint (hidden := true) "`N * ε ≤ n * ε < ε * (n + 1)`. Cast `{hn}` first."
  hint (hidden := true) "Try `have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr {hn}`."
  have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  hint "Now multiply out the fraction in `{hN}`."
  hint (hidden := true) "Try `rw [div_lt_iff₀ {hε}] at {hN}`."
  rw [div_lt_iff₀ hε] at hN
  hint "Now multiply out the fraction in the goal."
  hint (hidden := true) "Try `rw [div_lt_iff₀ (by positivity)]`."
  rw [div_lt_iff₀ (by positivity)]
  hint "Which inequality between `N * ε` and `n * ε` would finish it?"
  hint (hidden := true) "`gcongr` proves `N * ε ≤ n * ε` from `hN'`."
  hint (hidden := true) "Try `have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr`."
  have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

This fact is now in your inventory as `one_div_add_one_lt`.

# On paper
Since $\varepsilon > 0$, multiplying $\frac1\varepsilon < N$ by $\varepsilon$ gives $1 < N\varepsilon$. Since $N \le n$ and $\varepsilon > 0$, also $N\varepsilon \le n\varepsilon$. Hence $1 < n\varepsilon < n\varepsilon + \varepsilon = (n+1)\varepsilon$. Dividing by the positive number $n + 1$ gives $\frac{1}{n+1} < \varepsilon$.
-/
