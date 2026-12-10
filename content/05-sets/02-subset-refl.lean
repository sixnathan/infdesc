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
id: sets.subset-refl
title: Every set is a subset of itself
new_theorems: Set.Subset.refl
disabled_theorems: Set.Subset.refl
new_definitions: Set.Subset
blocked_theorems: Set.Subset.rfl subset_refl subset_rfl le_refl Preorder.le_refl
---

# Intro

A set `A` is a *subset* of `B`, written `A ⊆ B` (type `\sub`), when every element of `A` is also
an element of `B`. In symbols: `∀ x, x ∈ A → x ∈ B`.

That is a universally quantified implication, so the book's strategy is the one from Chapter 1:

> To prove `A ⊆ B`, take an arbitrary `x`, assume `x ∈ A`, and show `x ∈ B`.

In Lean the matching move is `intro x hx`: Lean unfolds `⊆` for you.
-/

/-- Every set is a subset of itself: $A \subseteq A$. -/
theorem sets_subset_refl {α : Type} (A : Set α) : A ⊆ A := by
  hint "`A ⊆ A` is a \"for all ... implies ...\" statement. How does the book start proving one?"
  hint (hidden := true) "Let `x` be an element of `A`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "Compare the goal with your hypotheses."
  hint (hidden := true) "You need `x ∈ A` and you have `hx : x ∈ A`. Use `exact hx`."
  exact hx

/-!
# Conclusion

`A ⊆ B` is just a "for all ... implies ..." statement wearing a costume, so `intro` opens it up.

This fact is in the library as `Set.Subset.refl`, and from now on you may use it.
-/
