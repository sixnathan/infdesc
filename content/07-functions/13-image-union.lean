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
id: functions.image-union
title: Image of a union
new_theorems: Set.image_union
disabled_theorems: Set.image_union
disabled_tactics: simp
---

# Intro

Images preserve unions. Expect a proof by cases in each direction.
-/

/-- $f[A \cup B] = f[A] \cup f[B]$. -/
theorem functions_image_union {X Y : Type} (f : X → Y) (A B : Set X) :
    f '' (A ∪ B) = f '' A ∪ f '' B := by
  hint "`ext y` and `constructor`."
  ext y
  constructor
  · hint "Unpack: `rintro ⟨x, hx, rfl⟩`, then split `hx` with `rcases hx with ha | hb`."
    rintro ⟨x, hx, rfl⟩
    rcases hx with ha | hb
    · hint (hidden := true) "`left` then `exact ⟨x, ha, rfl⟩`."
      left
      exact ⟨x, ha, rfl⟩
    · right
      exact ⟨x, hb, rfl⟩
  · hint "Now `y` is in one of two images: `rintro (⟨x, ha, rfl⟩ | ⟨x, hb, rfl⟩)` splits the
      cases and unpacks them in one step."
    rintro (⟨x, ha, rfl⟩ | ⟨x, hb, rfl⟩)
    · hint (hidden := true) "`exact ⟨x, Or.inl ha, rfl⟩`, or `use x`, `constructor`, `left`, ..."
      exact ⟨x, Or.inl ha, rfl⟩
    · exact ⟨x, Or.inr hb, rfl⟩

/-!
# Conclusion

For intersections only `f[A ∩ B] ⊆ f[A] ∩ f[B]` holds in general. Can you find an `f` where the
two sides differ?
-/
