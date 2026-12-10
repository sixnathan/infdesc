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

Recall `field_simp` from the Inequalities world: it multiplies out denominators it can show are
non-zero, after which `ring` can often finish.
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
  hint "Scratch work first: simplify `(n + 2) / (n + 1) - 1`. Which level have you seen this in?"
  hint (hidden := true) "`(n + 2) / (n + 1) - 1 = 1 / (n + 1)`, so this is the previous level in
  disguise. Start the same way: `intro ε hε` and get `N` with `1 / ε < N`."
  hint (hidden := true) "`intro ε hε`, `obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)`, `use N`,
  `intro n hn`."
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  use N
  intro n hn
  hint "Turn the scratch-work identity into a hypothesis you can rewrite with."
  hint (hidden := true) "State it with `have`, and prove it with `field_simp` (clears the
  denominator `n + 1`) and `ring`."
  hint (hidden := true) "`have key : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by`
  and on the next lines `field_simp` and `ring`."
  have key : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  hint "Use `{key}` on the goal."
  hint (hidden := true) "`rw [{key}]`: the goal becomes the one from the previous level."
  rw [key]
  hint "Finish as in the previous level."
  hint (hidden := true) "`rw [abs_of_pos (by positivity)]`, then `exact one_div_add_one_lt ε N n {hε} {hN} {hn}`."
  rw [abs_of_pos (by positivity)]
  exact one_div_add_one_lt ε N n hε hN hn

/-!
# Conclusion

`rw [key]` worked even though the goal displays `(fun n => ...) n - 1`: Lean matches up to
unfolding such function applications. When it does not, `show` lets you restate the goal in the
form you want.
-/
