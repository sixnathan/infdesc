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
id: injections.preimage-image-inj
title: Injections and preimages
blocked_theorems: Function.Injective.preimage_image Set.preimage_image_eq
---

# Intro

In the Functions world you proved `A ⊆ f ⁻¹' (f '' A)`. When `f` is injective the two sides are
equal: nothing outside `A` can share an output with an element of `A`.
-/

/-- If $f$ is injective, then $f^{-1}[f[A]] = A$. -/
theorem injections_preimage_image {X Y : Type} (f : X → Y) (hf : Function.Injective f)
    (A : Set X) : f ⁻¹' (f '' A) = A := by
  hint "Double containment: `apply Set.Subset.antisymm`."
  apply Set.Subset.antisymm
  · hint "Take `x` in the preimage, and say what that means: `intro x hx` then
      `change f x ∈ f '' A at hx`."
    intro x hx
    change f x ∈ f '' A at hx
    hint "Unpack `hx`: some `a ∈ A` has `f a = f x`. `obtain ⟨a, ha, hax⟩ := hx`."
    obtain ⟨a, ha, hax⟩ := hx
    hint "Injectivity turns `hax : f a = f x` into `a = x`."
    hint (hidden := true) "`have h := hf hax`, then `rw [← h]` and `exact ha`."
    have h := hf hax
    rw [← h]
    exact ha
  · hint "You did this one in the Functions world."
    hint (hidden := true) "`exact Set.subset_preimage_image f A`."
    exact Set.subset_preimage_image f A

/-!
# Conclusion

Dually, if `f` is surjective then `f '' (f ⁻¹' B) = B`.
-/
