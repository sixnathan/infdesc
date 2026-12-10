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

Lean lemma for multiplying out a fraction in an inequality:

* `div_lt_iff₀ (hc : 0 < c) : a / c < b ↔ a < b * c`

It can be used with `rw`, in the goal or at a hypothesis. A side condition such as `0 < x + 1`
can be supplied inline as `(by positivity)`.

Recall `gcongr` from the Inequalities world: it proves an inequality between two expressions of
the same shape by comparing the parts that differ. For instance it reduces `a * c ≤ b * c` to
`a ≤ b`, finds that among the hypotheses, and checks `0 ≤ c` itself.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $ε > 0$ and $\frac{1}{ε} < N \le n$, then $\frac{1}{n+1} < ε$. -/
theorem convergence_shrinking (ε : ℝ) (N n : ℕ) (hε : 0 < ε) (hN : 1 / ε < N) (hn : N ≤ n) :
    1 / ((n : ℝ) + 1) < ε := by
  hint "Fractions are awkward in inequalities. Plan on paper: what do `{hN}` and the goal say
  once the denominators are multiplied out?"
  hint (hidden := true) "`{hN}` becomes `1 < N * ε` and the goal `1 < ε * (n + 1)`. Since `N ≤ n`
  and `ε > 0`, `N * ε ≤ n * ε < ε * (n + 1)`. First move `{hn}` into the reals."
  hint (hidden := true) "`have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr {hn}`"
  have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  hint "Now multiply out the fraction in `{hN}`."
  hint (hidden := true) "`rw [div_lt_iff₀ {hε}] at {hN}`"
  rw [div_lt_iff₀ hε] at hN
  hint "Now multiply out the fraction in the goal."
  hint (hidden := true) "`rw [div_lt_iff₀ (by positivity)]`"
  rw [div_lt_iff₀ (by positivity)]
  hint "Which inequality between `N * ε` and `n * ε` would let `linarith` finish?"
  hint (hidden := true) "You need `N * ε ≤ n * ε`; `gcongr` proves it from `hN'`."
  hint (hidden := true) "`have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr`"
  have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr
  hint (hidden := true) "`linarith` finishes."
  linarith

/-!
# Conclusion

This fact is now in your inventory as `one_div_add_one_lt`, so you do not need to repeat this
scratch work.
-/
