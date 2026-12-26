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
id: gym-images.when-they-meet-too-late
title: "Meeting too late"
difficulty: 2
tags: functions images composition counterexamples
needs: functions
---
-/

/-- It is *not* true that for all $f, g : \mathbb{N} \to \mathbb{N}$ and all $A, B \subseteq \mathbb{N}$: $(g \circ f)[A] \cap (g \circ f)[B] \subseteq g[f[A] \cap f[B]]$. -/
theorem gym_images_when_they_meet_too_late :
    ¬ ∀ (f g : ℕ → ℕ) (A B : Set ℕ), (g ∘ f) '' A ∩ (g ∘ f) '' B ⊆ g '' (f '' A ∩ f '' B) := by
  hint (hidden := true) "You want two points that are still different after $f$ and equal after $g$."
  hint (hidden := true) "Let $f$ be the identity and $g$ constant."
  hint (hidden := true) "Try `intro h`, then `have h0 := h id (fun _ ↦ 0) {0} {1}`."
  intro h
  have h0 := h id (fun _ ↦ 0) {0} {1}
  have h1 : (0 : ℕ) ∈ ((fun _ ↦ 0) ∘ id) '' ({0} : Set ℕ) ∩ ((fun _ ↦ 0) ∘ id) '' ({1} : Set ℕ) :=
    ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩
  obtain ⟨y, ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩, -⟩ := h0 h1
  have ha' : a = 0 := ha
  have hb' : b = 1 := hb
  have hay' : a = y := hay
  have hby' : b = y := hby
  omega

/-!
# Conclusion
Two points can meet after $g$ without having met after $f$.

# On paper
Let $f = \mathrm{id}$, $g(n) = 0$, $A = \{0\}$, $B = \{1\}$. Both $(g \circ f)[A]$ and $(g \circ f)[B]$ are $\{0\}$, so the left side is $\{0\}$. But $f[A] \cap f[B] = \{0\} \cap \{1\} = \emptyset$, so the right side is empty.
-/
