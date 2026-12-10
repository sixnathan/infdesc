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
id: convergence.one-over-n
title: One over n
new_theorems: one_div_add_one_lt sub_zero
---

# Intro

Now the real thing: $\frac{1}{n+1} \to 0$.

You may use the result of the previous level as

* `one_div_add_one_lt ε N n hε hN hn : 1 / ((n : ℝ) + 1) < ε`

(for `hε : 0 < ε`, `hN : 1 / ε < N`, `hn : N ≤ n`). To simplify `|1 / (n + 1) - 0|`, use
`sub_zero a : a - 0 = a`, and then remove the bars with `abs_of_pos h : |a| = a`, valid for
`h : 0 < a` (from the Inequalities world).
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

/-- $\frac{1}{n+1} \to 0$. -/
theorem convergence_one_over_n : ConvergesTo (fun n => 1 / ((n : ℝ) + 1)) 0 := by
  hint "Which `N` will work? Look at the hypotheses of `one_div_add_one_lt`."
  hint (hidden := true) "You want `N` with `1 / ε < N`. After `intro ε hε`, the Archimedean
  property provides one."
  hint (hidden := true) "`intro ε hε`, then `obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)`."
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  hint "Is this `N` the one you need?"
  hint (hidden := true) "`use N`, then `intro n hn`."
  use N
  intro n hn
  hint "Simplify the left-hand side until it matches the conclusion of the previous level."
  hint (hidden := true) "Get rid of the `- 0` with `sub_zero`, then remove the bars with
  `abs_of_pos`."
  hint (hidden := true) "`rw [sub_zero, abs_of_pos (by positivity)]`"
  rw [sub_zero, abs_of_pos (by positivity)]
  hint "This is the previous level."
  hint (hidden := true) "`exact one_div_add_one_lt ε N n {hε} {hN} {hn}`"
  exact one_div_add_one_lt ε N n hε hN hn

/-!
# Conclusion

Note how the proof is written *forwards* but discovered *backwards*: the scratch work told us
which `N` to choose. This is the archetypal ε–N proof. Almost every limit you compute by hand reduces to it.
-/
