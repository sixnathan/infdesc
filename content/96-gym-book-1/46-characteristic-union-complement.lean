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
id: gym-book-1.characteristic-union-complement
title: "Characteristic functions of unions and complements"
difficulty: 2
tags: functions characteristic-functions
needs: functions
---

# Intro

`χ A x = if x ∈ A then 1 else 0`, in `ℕ`. Use `unfold χ`, `by_cases`, and `ite_eq_left` / `ite_eq_right`. $X \setminus A$ is `Aᶜ` (no truncation).
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- For $A, B \subseteq X$: $\chi_{A \cup B} = \chi_A + \chi_B - \chi_A \chi_B$ and $\chi_{X \setminus A} = 1 - \chi_A$. (Book, Exercise 3.1.28) -/
theorem book1_characteristic_union_complement {X : Type} (A B : Set X) :
    χ (A ∪ B) = (fun x ↦ χ A x + χ B x - χ A x * χ B x) ∧ χ Aᶜ = (fun x ↦ 1 - χ A x) := by
  hint (hidden := true) "Compare values at each $x$, splitting on whether $x \\in A$ and $x \\in B$. Each case is arithmetic with $0$s and $1$s."
  hint (hidden := true) "Build the membership facts first, e.g. `have hab : x ∈ A ∪ B := Or.inl ha`, then `rw [ite_eq_left hab, …]`."
  hint (hidden := true) "Try `constructor`, then `funext x` and `unfold χ`."
  constructor
  · funext x
    unfold χ
    by_cases ha : x ∈ A
    · have hab : x ∈ A ∪ B := Or.inl ha
      rw [ite_eq_left hab, ite_eq_left ha]
      by_cases hb : x ∈ B
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb]
    · rw [ite_eq_right ha]
      by_cases hb : x ∈ B
      · have hab : x ∈ A ∪ B := Or.inr hb
        rw [ite_eq_left hab, ite_eq_left hb]
      · have hab : x ∉ A ∪ B := fun h ↦ h.elim ha hb
        rw [ite_eq_right hab, ite_eq_right hb]
  · funext x
    unfold χ
    by_cases ha : x ∈ A
    · have hc : x ∉ Aᶜ := fun h ↦ h ha
      rw [ite_eq_right hc, ite_eq_left ha]
    · have hc : x ∈ Aᶜ := ha
      rw [ite_eq_left hc, ite_eq_right ha]

/-!
# On paper
Let $x \in X$. Union: if $x \in A$, then $x \in A \cup B$ and the right side is $1 + \chi_B(x) - \chi_B(x) = 1$. If $x \notin A$ and $x \in B$, it is $0 + 1 - 0 = 1 = \chi_{A \cup B}(x)$. If $x$ is in neither, both sides are $0$.

Complement: if $x \in A$ then $x \notin X \setminus A$ and $1 - 1 = 0$; if $x \notin A$ then $x \in X \setminus A$ and $1 - 0 = 1$. In both identities the functions agree at every point, so they are equal.
-/
