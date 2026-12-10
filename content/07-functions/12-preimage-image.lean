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
id: functions.preimage-image
title: Preimage of an image
new_theorems: Set.subset_preimage_image
disabled_theorems: Set.subset_preimage_image
disabled_tactics: simp
blocked_theorems: Set.image_subset_iff
---

# Intro

The other order: push `A` forward, then pull back. You get back at least `A`, but possibly more
(other inputs might have the same outputs as elements of `A`).
-/

/-- $A \subseteq f^{-1}[f[A]]$. -/
theorem functions_preimage_image {X Y : Type} (f : X → Y) (A : Set X) : A ⊆ f ⁻¹' (f '' A) := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Take `x ∈ A`: `intro x hx`."
  intro x hx
  hint "What does the goal really mean?"
  hint (hidden := true) "Use `change` to say it: membership of a preimage is about `f x`."
  hint (hidden := true) "`change f x ∈ f '' A`."
  change f x ∈ f '' A
  hint "What witness shows `f x` is in the image?"
  hint (hidden := true) "`exact ⟨x, hx, rfl⟩`."
  exact ⟨x, hx, rfl⟩

/-!
# Conclusion

In the next world you'll see that equality holds here exactly when `f` is *injective*.
-/
