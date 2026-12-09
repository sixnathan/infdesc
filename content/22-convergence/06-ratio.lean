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
id: convergence.ratio
title: A ratio of linear terms
---

# Intro

Consider $a_n = \frac{n+2}{n+1}$. Its terms are $2, \frac32, \frac43, \dots$, and they approach
`1`.

**Scratch work.** $\frac{n+2}{n+1} - 1 = \frac{1}{n+1}$, so this is the previous level in
disguise.

In Lean, prove the identity with `have`, rewrite with it, and continue as before. To prove
the identity, use `field_simp` (from the Inequalities world): it multiplies out denominators it
can show are non-zero, after which `ring` finishes.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If `1 / ε < N ≤ n` then `1 / (n + 1) < ε`. (You proved this in the level *Shrinking
fractions*.) -/
theorem one_div_add_one_lt (ε : ℝ) (N n : ℕ) (hε : 0 < ε) (hN : 1 / ε < N) (hn : N ≤ n) :
    1 / ((n : ℝ) + 1) < ε := by
  have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [div_lt_iff₀ hε] at hN
  rw [div_lt_iff₀ (by positivity)]
  have h2 : (N : ℝ) * ε ≤ n * ε := by gcongr
  linarith

/-- $\frac{n+2}{n+1} \to 1$. -/
theorem convergence_ratio : ConvergesTo (fun n => ((n : ℝ) + 2) / ((n : ℝ) + 1)) 1 := by
  hint "Start as before: `intro ε hε` and get `N` with `1 / ε < N`."
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  use N
  intro n hn
  hint "State the scratch-work identity:
  `have key : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by`
  and prove it on the next lines with `field_simp` (clears the denominator `n + 1`) and `ring`."
  have key : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  hint "Now `rw [{key}]` — the goal becomes the one from the previous level."
  rw [key]
  hint (hidden := true) "`rw [abs_of_pos (by positivity)]`, then `exact one_div_add_one_lt ε N n {hε} {hN} {hn}`."
  rw [abs_of_pos (by positivity)]
  exact one_div_add_one_lt ε N n hε hN hn

/-!
# Conclusion

`rw [key]` worked even though the goal displays `(fun n => ...) n - 1`: Lean matches up to
unfolding such function applications. When it does not, `show` lets you restate the goal in the
form you want.
-/
