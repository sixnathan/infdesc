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
id: gym-book-2.union-intersection-bijection
title: Union plus intersection
difficulty: 2
tags: finite-sets bijections
---

# Intro

`A ⊕ B` is the disjoint union $A \sqcup B$, with elements `Sum.inl a` and `Sum.inr b`. A subset `U` used as a type has elements `⟨z, hz⟩` with `hz : z ∈ U`. `[DecidablePred (· ∈ X)]` lets the map test `z ∈ X` with `if`.
-/

/-- Let $X, Y \subseteq Z$. There is a bijection $(X \cup Y) \sqcup (X \cap Y) \to X \sqcup Y$. (Book, Exercise 6.1.19(c)) -/
theorem gym_book2_union_intersection_bijection {Z : Type*} (X Y : Set Z) [DecidablePred (· ∈ X)] :
    ∃ f : (↥(X ∪ Y) ⊕ ↥(X ∩ Y)) → (↥X ⊕ ↥Y), Function.Bijective f := by
  hint (hidden := true) "Send $z \\in X \\cup Y$ to the $X$ copy if $z \\in X$, else to the $Y$ copy; send $z \\in X \\cap Y$ to the $Y$ copy. A point of $Y$'s copy is hit once: from the intersection if it is in $X$, from the union otherwise."
  hint (hidden := true) "Define the map by cases with `fun | Sum.inl z => if h : z.1 ∈ X then … else … | Sum.inr z => …` then check injectivity and surjectivity case by case."
  hint (hidden := true) "Try `refine ⟨fun | Sum.inl z => if h : z.1 ∈ X then Sum.inl ⟨z.1, h⟩ else Sum.inr ⟨z.1, z.2.resolve_left h⟩ | Sum.inr z => Sum.inr ⟨z.1, z.2.2⟩, ?_, ?_⟩`."
  refine ⟨fun
    | Sum.inl z => if h : z.1 ∈ X then Sum.inl ⟨z.1, h⟩ else Sum.inr ⟨z.1, z.2.resolve_left h⟩
    | Sum.inr z => Sum.inr ⟨z.1, z.2.2⟩, ?_, ?_⟩
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩) (⟨w, hw⟩ | ⟨w, hw⟩) h
    · by_cases hzX : z ∈ X <;> by_cases hwX : w ∈ X <;> simp [hzX, hwX] at h <;> simp [h]
    · by_cases hzX : z ∈ X
      · simp [hzX] at h
      · simp [hzX] at h
        exact absurd (h ▸ hw.1) hzX
    · by_cases hwX : w ∈ X
      · simp [hwX] at h
      · simp [hwX] at h
        exact absurd (h ▸ hz.1) hwX
    · simp at h
      simp [h]
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact ⟨Sum.inl ⟨x, Or.inl hx⟩, by simp [hx]⟩
    · by_cases hyX : y ∈ X
      · exact ⟨Sum.inr ⟨y, hyX, hy⟩, rfl⟩
      · exact ⟨Sum.inl ⟨y, Or.inr hy⟩, by simp [hyX]⟩

/-!
# On paper
Define $f$ on $X \cup Y$ by $f(z) = (z, 0)$ if $z \in X$ and $f(z) = (z, 1)$ otherwise (then $z \in Y$), and on $X \cap Y$ by $f(z) = (z, 1)$. Injective: on each piece $f$ is injective, and $f$ never sends a union element $z$ and an intersection element $w$ to the same place, since $(z, 1)$ from the union needs $z \notin X$ while $w \in X$. Surjective: $(x, 0)$ is $f(x)$ for $x$ in the union; $(y, 1)$ is $f(y)$ from the intersection if $y \in X$, and from the union if $y \notin X$.
-/
