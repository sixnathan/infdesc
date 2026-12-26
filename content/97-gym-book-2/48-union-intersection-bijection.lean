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
difficulty: 3
tags: bijections finite-sets
needs: finite-sets
---

# Intro

The disjoint union of $A$ and $B$ is $A \sqcup B = (A \times \{0\}) \cup (B \times \{1\})$: a copy of each, told apart by the tag. `[DecidablePred (· ∈ X)]` lets a function test `z ∈ X` with `if`.
-/

/-- Let $X, Y \subseteq Z$. There is a function $f : Z \times \mathbb{N} \to Z \times \mathbb{N}$ that restricts to a bijection $(X \cup Y) \sqcup (X \cap Y) \to X \sqcup Y$: it maps the first set into the second, is injective on the first, and every element of the second is a value. (Book, Exercise 6.1.19(c)) -/
theorem gym_book2_union_intersection_bijection {Z : Type*} (X Y : Set Z) [DecidablePred (· ∈ X)] :
    ∃ f : Z × ℕ → Z × ℕ,
      (∀ p ∈ (X ∪ Y) ×ˢ ({0} : Set ℕ) ∪ (X ∩ Y) ×ˢ ({1} : Set ℕ),
        f p ∈ X ×ˢ ({0} : Set ℕ) ∪ Y ×ˢ ({1} : Set ℕ)) ∧
      (∀ p ∈ (X ∪ Y) ×ˢ ({0} : Set ℕ) ∪ (X ∩ Y) ×ˢ ({1} : Set ℕ),
        ∀ q ∈ (X ∪ Y) ×ˢ ({0} : Set ℕ) ∪ (X ∩ Y) ×ˢ ({1} : Set ℕ), f p = f q → p = q) ∧
      (∀ r ∈ X ×ˢ ({0} : Set ℕ) ∪ Y ×ˢ ({1} : Set ℕ),
        ∃ p ∈ (X ∪ Y) ×ˢ ({0} : Set ℕ) ∪ (X ∩ Y) ×ˢ ({1} : Set ℕ), f p = r) := by
  hint (hidden := true) "Send $(z, 0)$ to $(z, 0)$ if $z \\in X$, and everything else to $(z, 1)$. A point $(y, 1)$ of $Y$'s copy is hit once: from the intersection if $y \\in X$, from the union otherwise."
  hint (hidden := true) "Try `use fun p => if p.1 ∈ X ∧ p.2 = 0 then (p.1, 0) else (p.1, 1)`. In each part, take points apart with `rintro ⟨z, i⟩`, unfold membership with `simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff]`, and split with `rcases`."
  hint (hidden := true) "With `i` known, `by_cases hx : z ∈ X` and `simp [hx]` decide the `if`."
  use fun p => if p.1 ∈ X ∧ p.2 = 0 then (p.1, 0) else (p.1, 1)
  constructor
  · rintro ⟨z, i⟩ hp
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff] at hp
    rcases hp with ⟨hz, rfl⟩ | ⟨⟨hx, hy⟩, rfl⟩
    · by_cases hx : z ∈ X
      · simp [hx]
      · simp [hx]
        tauto
    · simp [hy]
  constructor
  · rintro ⟨z, i⟩ hp ⟨w, j⟩ hq h
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff] at hp hq
    rcases hp with ⟨hz, rfl⟩ | ⟨⟨hzx, hzy⟩, rfl⟩ <;> rcases hq with ⟨hw, rfl⟩ | ⟨⟨hwx, hwy⟩, rfl⟩
    · by_cases hzx : z ∈ X <;> by_cases hwx : w ∈ X <;> simp [hzx, hwx] at h <;> simp [h]
    · by_cases hzx : z ∈ X <;> simp [hzx] at h
      rw [h] at hzx
      exfalso
      exact hzx hwx
    · by_cases hwx : w ∈ X <;> simp [hwx] at h
      rw [h] at hzx
      exfalso
      exact hwx hzx
    · simp at h
      simp [h]
  · rintro ⟨z, i⟩ hr
    simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff] at hr
    rcases hr with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · use (z, 0)
      simp [hx]
    · by_cases hx : z ∈ X
      · use (z, 1)
        simp [hx, hy]
      · use (z, 0)
        simp [hx, hy]

/-!
# On paper
Define $f(z, i) = (z, 0)$ if $z \in X$ and $i = 0$, and $f(z, i) = (z, 1)$ otherwise. On $(X \cup Y) \times \{0\}$, $f$ sends $z \in X$ to $(z, 0) \in X \times \{0\}$ and $z \in Y \setminus X$ to $(z, 1) \in Y \times \{1\}$; on $(X \cap Y) \times \{1\}$ it sends $z$ to $(z, 1) \in Y \times \{1\}$. Injective: $f$ keeps the first coordinate, and $f$ never sends a union element $(z, 0)$ and an intersection element $(z, 1)$ to the same place, since $f(z, 0) = (z, 1)$ needs $z \notin X$ while $z \in X \cap Y$. Surjective: $(x, 0) = f(x, 0)$ for $x \in X$; $(y, 1)$ is $f(y, 1)$ if $y \in X$ (then $y \in X \cap Y$), and $f(y, 0)$ if $y \notin X$.
-/
