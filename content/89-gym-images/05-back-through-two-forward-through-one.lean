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
id: gym-images.back-through-two-forward-through-one
title: "Back through two, forward through one"
difficulty: 2
tags: functions images preimages composition
blocked_theorems: Set.image_preimage_eq_inter_range Set.image_preimage_eq_range_inter Set.preimage_comp
---
-/

/-- For $f : X \to Y$, $g : Y \to Z$ and $C \subseteq Z$: $f[(g \circ f)^{-1}[C]] = g^{-1}[C] \cap f[X]$. -/
theorem gym_images_back_through_two_forward_through_one {X Y Z : Type} (f : X → Y) (g : Y → Z) (C : Set Z) :
    f '' ((g ∘ f) ⁻¹' C) = g ⁻¹' C ∩ Set.range f := by
  hint (hidden := true) "`Set.range f` is $f[X]$: `y ∈ Set.range f` says that `f x = y` for some `x`. What does $x \\in (g \\circ f)^{-1}[C]$ say?"
  hint (hidden := true) "It says $g(f(x)) \\in C$, which is the same as $f(x) \\in g^{-1}[C]$. Lean accepts one for the other."
  hint (hidden := true) "Try `ext y`, `constructor`, `rintro ⟨x, hx, rfl⟩`."
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, ⟨x, rfl⟩⟩
  · rintro ⟨hy, ⟨x, rfl⟩⟩
    exact ⟨x, hy, rfl⟩

/-!
# Conclusion
Points of $g^{-1}[C]$ that $f$ never reaches are lost, and nothing else is.

# On paper
($\subseteq$) Let $y = f(x)$ with $g(f(x)) \in C$. Then $g(y) \in C$, and $y$ is a value of $f$.

($\supseteq$) Let $g(y) \in C$ and $y = f(x)$. Then $g(f(x)) \in C$, so $x \in (g \circ f)^{-1}[C]$, and $y = f(x)$.
-/
