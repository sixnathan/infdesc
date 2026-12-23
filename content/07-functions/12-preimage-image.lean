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
disabled_tactics: simp tauto
blocked_theorems: Set.image_subset_iff
---

# Intro

The other order: push `A` forward, then pull back. You get at least `A`, maybe more: other
inputs can share outputs with elements of `A`.
-/

/-- $A \subseteq f^{-1}[f[A]]$. -/
theorem functions_preimage_image {X Y : Type} (f : X → Y) (A : Set X) : A ⊆ f ⁻¹' (f '' A) := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What does the goal really mean?"
  hint (hidden := true) "Preimage membership is about `f x`. Use `change`."
  hint (hidden := true) "Try `change f x ∈ f '' A`."
  change f x ∈ f '' A
  hint "What witness shows `f x` is in the image?"
  hint (hidden := true) "Try `exact ⟨x, hx, rfl⟩`."
  exact ⟨x, hx, rfl⟩

/-!
# Conclusion

Equality holds for every $A$ exactly when `f` is *injective*.

# On paper

Let $x \in A$. To show $x \in f^{-1}[f[A]]$ we must show $f(x) \in f[A]$. This holds because $x$ itself is an element of $A$ that $f$ sends to $f(x)$. Hence $A \subseteq f^{-1}[f[A]]$.
-/
