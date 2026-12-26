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
id: gym-images.there-and-back-again
title: "There, back, and there again"
difficulty: 2
tags: functions images preimages
blocked_theorems: Set.image_preimage_image Set.preimage_image_preimage
needs: functions
---
-/

/-- For $f : X \to Y$, $A \subseteq X$ and $B \subseteq Y$: $f[f^{-1}[f[A]]] = f[A]$ and $f^{-1}[f[f^{-1}[B]]] = f^{-1}[B]$. -/
theorem gym_images_there_and_back_again {X Y : Type} (f : X → Y) (A : Set X) (B : Set Y) :
    f '' (f ⁻¹' (f '' A)) = f '' A ∧ f ⁻¹' (f '' (f ⁻¹' B)) = f ⁻¹' B := by
  hint (hidden := true) "Neither $f^{-1}[f[A]] = A$ nor $f[f^{-1}[B]] = B$ is true in general. The third step repairs the loss."
  hint (hidden := true) "In the first equation, a point of the left side is $f(x)$ with $f(x) \\in f[A]$. Look at what that says before you unpack more."
  hint (hidden := true) "Try `constructor`, `ext y`, `constructor`, `rintro ⟨x, hx, rfl⟩`."
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  · ext x
    constructor
    · rintro ⟨x', hx', e⟩
      show f x ∈ B
      rw [← e]
      exact hx'
    · intro hx
      exact ⟨x, hx, rfl⟩

/-!
# Conclusion
Going there and back can lose information once, but not twice.

# On paper
*First.* If $y = f(x)$ with $x \in f^{-1}[f[A]]$, then $y = f(x) \in f[A]$. Conversely let $y = f(x)$, $x \in A$. Then $f(x) \in f[A]$, so $x \in f^{-1}[f[A]]$ and $y \in f[f^{-1}[f[A]]]$. *Second.* If $f(x) \in f[f^{-1}[B]]$, then $f(x) = f(x^\prime)$ with $f(x^\prime) \in B$, so $f(x) \in B$. Conversely, if $f(x) \in B$, then $x \in f^{-1}[B]$ and so $f(x) \in f[f^{-1}[B]]$.
-/
