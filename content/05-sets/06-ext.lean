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
id: sets.ext
title: Set equality
new_tactics: ext
new_theorems: Set.ext
---

# Intro

Two sets are equal when they have exactly the same elements. This is the *axiom of
extensionality*:

> To prove `A = B`, take an arbitrary `x` and show `x ∈ A ↔ x ∈ B`.

The tactic `ext x` does this: it turns a goal `A = B` into `x ∈ A ↔ x ∈ B` for a fresh `x`. Then
prove the `↔` as usual, with `constructor`, one direction at a time.
-/

/-- $\{x \mid P(x) \wedge Q(x)\} = \{x \mid Q(x) \wedge P(x)\}$. -/
theorem sets_ext {α : Type} (P Q : α → Prop) : {x | P x ∧ Q x} = {x | Q x ∧ P x} := by
  hint "To prove two sets are equal, compare their elements: `ext x`."
  ext x
  hint "Unfold the memberships with `rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]`, then prove the
    `↔` with `constructor`."
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · hint "Assume the left side and take it apart: `intro h` and then `obtain ⟨hP, hQ⟩ := h`."
    intro h
    obtain ⟨hP, hQ⟩ := h
    hint (hidden := true) "Build the conjunction in the other order: `exact ⟨hQ, hP⟩`."
    exact ⟨hQ, hP⟩
  · intro h
    obtain ⟨hQ, hP⟩ := h
    exact ⟨hP, hQ⟩

/-!
# Conclusion

`ext x` is the Lean form of "two sets are equal when they have the same elements". The
underlying theorem is `Set.ext`.
-/
