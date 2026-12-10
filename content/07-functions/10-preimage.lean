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
id: functions.preimage
title: Preimages
new_tactics: change
new_theorems: Set.mem_preimage Set.preimage_inter
disabled_theorems: Set.preimage_inter
new_definitions: Set.preimage
disabled_tactics: simp
---

# Intro

The *preimage* of a set `B ⊆ Y` under `f : X → Y` is the set of inputs that `f` sends into `B`.
The book writes `f⁻¹[B]`; Lean writes `f ⁻¹' B` (type `\-1'`).

    Set.mem_preimage : x ∈ f ⁻¹' B ↔ f x ∈ B

This holds by definition, and it's a good moment to learn `change`: it replaces the goal by
another statement that is *equal by definition*, which you type in. Lean checks the two agree.
For instance, with `g : ℕ → ℕ` and `S : Set ℕ`, a goal `n ∈ g ⁻¹' S` can be restated with
`change g n ∈ S`.
-/

/-- $f^{-1}[B \cap C] = f^{-1}[B] \cap f^{-1}[C]$. -/
theorem functions_preimage_inter {X Y : Type} (f : X → Y) (B C : Set Y) :
    f ⁻¹' (B ∩ C) = f ⁻¹' B ∩ f ⁻¹' C := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "`ext x`."
  ext x
  hint "What does each membership mean? Can you restate the goal in plainer terms?"
  hint (hidden := true) "Use `change`: the left side means `f x ∈ B ∩ C`, the right side means
    `f x ∈ B ∧ f x ∈ C`."
  hint (hidden := true) "`change f x ∈ B ∩ C ↔ f x ∈ B ∧ f x ∈ C`."
  change f x ∈ B ∩ C ↔ f x ∈ B ∧ f x ∈ C
  hint "Have you seen a theorem that says exactly this?"
  hint (hidden := true) "Now `rw [Set.mem_inter_iff]` finishes."
  rw [Set.mem_inter_iff]

/-!
# Conclusion

Preimages are very well behaved: they preserve `∩`, `∪` and complements. (Images only preserve
`∪`.) The library calls this one `Set.preimage_inter`.
-/
