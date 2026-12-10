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
id: probability.impossible-event
title: The impossible event
new_theorems: prob_univ Finset.card_empty zero_div
disabled_tactics: simp norm_num field_simp
---

# Intro

The **impossible event** $\varnothing$ contains no outcomes. Its probability is $0/|\Omega| = 0$.

Tools:

* `Finset.card_empty : (∅ : Finset α).card = 0`;
* `push_cast` turns the cast `((0 : ℕ) : ℚ)` into the rational number `0`;
* `zero_div : 0 / a = 0`.
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- Proved in an earlier level. -/
lemma prob_univ {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (Finset.univ : Finset Ω) = 1 := by
  unfold prob
  rw [Finset.card_univ]
  apply div_self
  exact_mod_cast Fintype.card_ne_zero

/-- The impossible event has probability $0$. -/
theorem probability_impossible_event {Ω : Type} [Fintype Ω] : prob (∅ : Finset Ω) = 0 := by
  hint "Look inside `prob`, then count."
  hint (hidden := true) "Unfold `prob`, then count the empty set with `Finset.card_empty`."
  hint (hidden := true) "Try `unfold prob` and then `rw [Finset.card_empty]`."
  unfold prob
  rw [Finset.card_empty]
  hint "The numerator is `↑0`, a natural number zero viewed in `ℚ`. Simplify the cast."
  hint (hidden := true) "`push_cast`"
  push_cast
  hint "What is `0` divided by anything?"
  hint (hidden := true) "Finish with `rw [zero_div]`."
  rw [zero_div]

/-!
# Conclusion

Note that this did not need $\Omega$ to be nonempty: $0 / 0 = 0$ in Lean, by convention.
-/
