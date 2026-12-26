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
id: gym-book-3.party-of-six
title: "Friends and enemies at a party of six"
difficulty: 3
tags: ramsey pigeonhole
needs: counting
---

# Intro
The people are `Fin 6`; `R a b` means $a$ and $b$ are friends, and otherwise enemies. Symmetry of $R$ is not even needed for the argument as stated.
-/

open Finset

/-- Among six people, each pair being friends or enemies, there are three people who are all friends with each other or all enemies of each other. (Book, Exercise 8.1.35) -/
theorem book3_party_of_six (R : Fin 6 → Fin 6 → Prop) [DecidableRel R] :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((R a b ∧ R a c ∧ R b c) ∨ (¬ R a b ∧ ¬ R a c ∧ ¬ R b c)) := by
  hint (hidden := true) "`Finset.two_lt_card : 2 < s.card ↔ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c` takes three different elements out of a set with more than two."
  hint (hidden := true) "Person $0$ has $5$ others, so (`Finset.card_filter_add_card_filter_not`) at least $3$ of them are all friends of $0$ or all enemies of $0$. Among those three, a friendly pair (or a hostile pair) forms a triangle with $0$; otherwise the three themselves work."
  hint (hidden := true) "Try `have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter (fun x : Fin 6 => x ≠ 0)) (R 0)`."
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter (fun x : Fin 6 => x ≠ 0)) (R 0)
  have h5 : (univ.filter (fun x : Fin 6 => x ≠ 0)).card = 5 := by decide
  rw [h5] at hsplit
  by_cases hA : 2 < ((univ.filter (fun x : Fin 6 => x ≠ 0)).filter (R 0)).card
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hA
    simp at hx hy hz
    by_cases hxy' : R x y
    · exact ⟨0, x, y, (by omega), (by omega), hxy, Or.inl ⟨hx.2, hy.2, hxy'⟩⟩
    by_cases hxz' : R x z
    · exact ⟨0, x, z, (by omega), (by omega), hxz, Or.inl ⟨hx.2, hz.2, hxz'⟩⟩
    by_cases hyz' : R y z
    · exact ⟨0, y, z, (by omega), (by omega), hyz, Or.inl ⟨hy.2, hz.2, hyz'⟩⟩
    exact ⟨x, y, z, hxy, hxz, hyz, Or.inr ⟨hxy', hxz', hyz'⟩⟩
  · have hB : 2 < ((univ.filter (fun x : Fin 6 => x ≠ 0)).filter (fun x => ¬ R 0 x)).card := by omega
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hB
    simp at hx hy hz
    by_cases hxy' : R x y
    · by_cases hxz' : R x z
      · by_cases hyz' : R y z
        · exact ⟨x, y, z, hxy, hxz, hyz, Or.inl ⟨hxy', hxz', hyz'⟩⟩
        · exact ⟨0, y, z, (by omega), (by omega), hyz, Or.inr ⟨hy.2, hz.2, hyz'⟩⟩
      · exact ⟨0, x, z, (by omega), (by omega), hxz, Or.inr ⟨hx.2, hz.2, hxz'⟩⟩
    · exact ⟨0, x, y, (by omega), (by omega), hxy, Or.inr ⟨hx.2, hy.2, hxy'⟩⟩

/-!
# On paper
Fix a person $v$. The other five are split into friends and enemies of $v$, so one group has at least $3$ people, say
friends $x, y, z$ (the enemy case is symmetric). If some pair among $x, y, z$ are friends, that pair with $v$ is a
triangle of mutual friends. Otherwise $x, y, z$ are pairwise enemies, a triangle of mutual enemies.
-/
