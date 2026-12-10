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
id: sets.powerset
title: Power sets
new_theorems: Set.mem_powerset_iff
new_definitions: Set.powerset
disabled_tactics: simp
blocked_theorems: Set.powerset_mono
---

# Intro

The *power set* `𝒫 A` (type `\powerset`) is the set of all subsets of `A`. Its elements are
themselves sets:

    Set.mem_powerset_iff : X ∈ 𝒫 A ↔ X ⊆ A

Rewrite with it to translate between the two.
-/

/-- If $A \subseteq B$ then $\mathcal{P}(A) \subseteq \mathcal{P}(B)$. -/
theorem sets_powerset_mono {α : Type} (A B : Set α) (h : A ⊆ B) : 𝒫 A ⊆ 𝒫 B := by
  hint "Elements of `𝒫 A` are sets. How does a subset proof start?"
  hint (hidden := true) "Take one: `intro X hX`."
  intro X hX
  hint "Translate both memberships into subset statements."
  hint (hidden := true) "`rw [Set.mem_powerset_iff] at hX ⊢`."
  rw [Set.mem_powerset_iff] at hX ⊢
  hint "You have `X ⊆ A` and `A ⊆ B`. You've seen this before."
  hint (hidden := true) "`exact Set.Subset.trans hX h`."
  exact Set.Subset.trans hX h

/-!
# Conclusion

Don't let the extra layer confuse you: `X ∈ 𝒫 A` is a statement about the set `X`, and it means
`X ⊆ A`.
-/
