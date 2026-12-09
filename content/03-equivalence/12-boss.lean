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
id: equivalence.boss
title: "Boss: the drinker paradox"
disabled_tactics: tauto
---

# Intro

In any non-empty pub there is a person such that, if that person is drinking, then *everyone*
in the pub is drinking.

That sounds absurd, but it is a theorem of logic. Here `α` is the (non-empty) set of people
in the pub, `a` is one of them, and `P x` means "`x` is drinking".

Hint for the informal proof: either everyone is drinking, or someone is not.
-/

variable (α : Type) (P : α → Prop)

/-- In a non-empty pub, there is someone such that if they drink, then everybody drinks. -/
theorem equivalence_boss (a : α) : ∃ x, P x → ∀ y, P y := by
  hint "Split into two cases: everyone drinks, or not everyone drinks."
  hint (hidden := true) "Try `by_cases h : ∀ y, P y`."
  by_cases h : ∀ y, P y
  · hint "If everyone drinks, any person works as the witness."
    hint (hidden := true) "Try `use a`, then `intro ha` and `exact h`."
    use a
    intro ha
    exact h
  · hint "If not everyone drinks, make that concrete: someone is not drinking."
    hint (hidden := true) "Try `push Not at h`, then `obtain ⟨b, hb⟩ := h`."
    push Not at h
    obtain ⟨b, hb⟩ := h
    hint "Choose the non-drinker as the witness. The implication is then true because its hypothesis is false."
    hint (hidden := true) "Try `use b`, then `intro hb'` and `contradiction`."
    use b
    intro hb'
    contradiction

/-!
# Conclusion

Congratulations! The paradox disappears once you remember how implication works: when the
chosen person is *not* drinking, "if they drink then everyone drinks" is true for free.

You have now finished Chapter 1. The worlds ahead build on these strategies, with sets,
functions, numbers and induction.
-/
