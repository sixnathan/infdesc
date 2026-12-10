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
id: cardinality.no-injection
title: No way back
new_theorems: not_le_of_gt
blocked_theorems: Function.cantor_injective
---

# Intro

Consequence: there is no injection from `Set α` into `α`.

A new lemma:

    not_le_of_gt : a < b → ¬ b ≤ a
-/

open Cardinal

/-- There is no injection $\mathcal{P}(\alpha) \to \alpha$. -/
theorem cardinality_no_injection {α : Type} (f : Set α → α) : ¬ Function.Injective f := by
  hint "The goal is a negation. Assume `f` is injective and look for a contradiction."
  hint (hidden := true) "`intro hf`"
  intro hf
  hint "What does an injection `Set α → α` say about cardinalities?"
  hint (hidden := true) "Turn the injection into an inequality with `Cardinal.mk_le_of_injective`."
  hint (hidden := true) "`have h₁ := Cardinal.mk_le_of_injective hf`"
  have h₁ := Cardinal.mk_le_of_injective hf
  hint "Which inequality from the last level contradicts `{h₁}`?"
  hint (hidden := true) "Record Cantor's inequality: `have h₂ : #α < #(Set α) := by` followed, on
    indented lines, by the proof from the last level."
  have h₂ : #α < #(Set α) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor #α
  hint (hidden := true) "`not_le_of_gt h₂` says `¬ #(Set α) ≤ #α`; apply it to `h₁`:
    `exact not_le_of_gt h₂ h₁`."
  exact not_le_of_gt h₂ h₁

/-!
# Conclusion

A negation `¬ P` is a function from proofs of `P` to `False`, so `not_le_of_gt h₂ h₁` is the
contradiction.
-/
