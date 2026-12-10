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
id: functions.image-preimage
title: Image of a preimage
new_theorems: Set.image_preimage_subset
disabled_theorems: Set.image_preimage_subset
disabled_tactics: simp
blocked_theorems: Set.image_subset_iff Set.MapsTo.image_subset Set.mapsTo_iff_image_subset
---

# Intro

Pull a set `B` back along `f`, then push it forward again. You land inside `B`, though maybe not
on all of it (some elements of `B` may not be outputs of `f` at all).
-/

/-- $f[f^{-1}[B]] \subseteq B$. -/
theorem functions_image_preimage {X Y : Type} (f : X → Y) (B : Set Y) : f '' (f ⁻¹' B) ⊆ B := by
  hint "Take an element of the image. What do you know about it?"
  hint (hidden := true) "Unpack it, with `rfl` to substitute the equation away."
  hint (hidden := true) "`rintro y ⟨x, hx, rfl⟩`."
  rintro y ⟨x, hx, rfl⟩
  hint "What does `hx` mean, by definition?"
  hint (hidden := true) "`hx : x ∈ f ⁻¹' B` means `f x ∈ B`. You can `change f x ∈ B at hx`, or
    just use it."
  hint (hidden := true) "`exact hx`."
  exact hx

/-!
# Conclusion

`change ... at h` works on hypotheses too.
-/
