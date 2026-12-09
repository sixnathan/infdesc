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
---

# Intro

This is the scratch work behind the most important example of the chapter, $\frac{1}{n+1} \to 0$.

**Claim.** If $ε > 0$, $\frac{1}{ε} < N$ and $N \le n$, then $\frac{1}{n+1} < ε$.

**Informal proof.** Multiply out: $\frac1ε < N$ means $1 < Nε$, and we want $1 < ε(n+1)$. Since
$N \le n$ and $ε > 0$, we get $Nε \le nε < ε(n + 1)$.

Lean lemma for multiplying out a fraction in an inequality:

* `div_lt_iff₀ (hc : 0 < c) : a / c < b ↔ a < b * c`

Rewrite with it in the hypothesis and in the goal; for the goal you need `0 < n + 1`, and
`(by positivity)` can supply that inline.

For $Nε \le nε$ use `gcongr` (met in the Inequalities world): it proves an inequality between two
expressions of the same shape by comparing the parts that differ. Here it reduces
`N * ε ≤ n * ε` to `N ≤ n` (as reals), finds that among the hypotheses, and checks `0 ≤ ε` itself.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $ε > 0$ and $\frac{1}{ε} < N \le n$, then $\frac{1}{n+1} < ε$. -/
theorem convergence_shrinking (ε : ℝ) (N n : ℕ) (hε : 0 < ε) (hN : 1 / ε < N) (hn : N ≤ n) :
    1 / ((n : ℝ) + 1) < ε := by
  hint "First move `{hn}` into the reals: `have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr {hn}`."
  have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  hint "Multiply out the fraction in `{hN}`: `rw [div_lt_iff₀ {hε}] at {hN}`."
  rw [div_lt_iff₀ hε] at hN
  hint "Now the goal: `rw [div_lt_iff₀ (by positivity)]`."
  rw [div_lt_iff₀ (by positivity)]
  hint "You need `N * ε ≤ n * ε`. Ask for it with
  `have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr`. (`gcongr` compares the two sides piece by piece:
  only `N` and `n` differ, and `hN'` compares those.)"
  have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr
  hint (hidden := true) "`linarith` finishes."
  linarith

/-!
# Conclusion

This fact is now in your inventory as `one_div_add_one_lt`, so you do not need to repeat this
scratch work.
-/
