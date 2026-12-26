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
goal_form: intro hf A
---

# Intro

You proved `A ⊆ f ⁻¹' (f '' A)` in the Functions world. Injectivity gives equality: nothing
outside `A` shares an output with an element of `A`.
-/

/-- If $f$ is injective, then $f^{-1}[f[A]] = A$. -/
theorem injections_preimage_image {X Y : Type} (f : X → Y) :
    Function.Injective f → ∀ (A : Set X), f ⁻¹' (f '' A) = A := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf A`."
  intro hf A
  hint "Two sets are equal when each contains the other."
  hint (hidden := true) "Try `apply Set.Subset.antisymm`."
  apply Set.Subset.antisymm
  · hint "Take `x` in the preimage, and say what that means."
    hint (hidden := true) "Try `intro x hx`, then `change f x ∈ f '' A at hx`."
    intro x hx
    change f x ∈ f '' A at hx
    hint "What does `hx : f x ∈ f '' A` give you?"
    hint (hidden := true) "Some `a ∈ A` has `f a = f x`."
    hint (hidden := true) "Try `obtain ⟨a, ha, hax⟩ := hx`."
    obtain ⟨a, ha, hax⟩ := hx
    hint "Which hypothesis haven't you used yet?"
    hint (hidden := true) "Injectivity turns `hax : f a = f x` into `a = x`."
    hint (hidden := true) "Try `have h := hf hax`, `rw [← h]`, then `exact ha`."
    have h := hf hax
    rw [← h]
    exact ha
  · hint "You proved this one in the Functions world."
    hint (hidden := true) "It holds for every `f`: `Set.subset_preimage_image`."
    hint (hidden := true) "Try `exact Set.subset_preimage_image f A`."
    exact Set.subset_preimage_image f A

/-!
# Conclusion

Dually, if `f` is surjective then `f '' (f ⁻¹' B) = B`.

# On paper

We prove both containments.

($\subseteq$) Let $x \in f^{-1}[f[A]]$. Then $f(x) \in f[A]$, so $f(a) = f(x)$ for some $a \in A$. Since $f$ is injective, $a = x$, and so $x \in A$.

($\supseteq$) If $x \in A$, then $f(x) \in f[A]$, so $x \in f^{-1}[f[A]]$. This containment holds for every function.
-/
