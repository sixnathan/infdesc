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
id: gym-book-2.evens-and-odds
title: Evens and odds are countably infinite
difficulty: 2
tags: countability bijections
needs: cardinality
---

# Intro

A set is *countably infinite* if there is a bijection from $\mathbb{N}$ to it.
-/

/-- The even natural numbers and the odd natural numbers are both countably infinite. (Book, Exercise 6.2.5) -/
theorem gym_book2_evens_and_odds :
    (∃ f : ℕ → {n : ℕ // Even n}, Function.Bijective f) ∧
      ∃ g : ℕ → {n : ℕ // Odd n}, Function.Bijective g := by
  hint (hidden := true) "$k \\mapsto 2k$ and $k \\mapsto 2k + 1$."
  hint (hidden := true) "`Even n` unfolds to `∃ r, n = r + r` and `Odd n` to `∃ k, n = 2 * k + 1`; use `Subtype.ext` for equality."
  hint (hidden := true) "Try `refine ⟨⟨fun k => ⟨2 * k, ⟨k, by ring⟩⟩, ?_, ?_⟩, ⟨fun k => ⟨2 * k + 1, ⟨k, rfl⟩⟩, ?_, ?_⟩⟩`."
  refine ⟨⟨fun k => ⟨2 * k, ⟨k, by ring⟩⟩, ?_, ?_⟩, ⟨fun k => ⟨2 * k + 1, ⟨k, rfl⟩⟩, ?_, ?_⟩⟩
  · intro a b h
    have h1 := congrArg Subtype.val h
    simp only at h1
    omega
  · rintro ⟨n, ⟨r, hr⟩⟩
    exact ⟨r, Subtype.ext (by simp only; omega)⟩
  · intro a b h
    have h1 := congrArg Subtype.val h
    simp only at h1
    omega
  · rintro ⟨n, ⟨k, hk⟩⟩
    exact ⟨k, Subtype.ext (by simp only; omega)⟩

/-!
# On paper
Let $f(k) = 2k$, an even number. It is injective ($2a = 2b \Rightarrow a = b$) and surjective (an even $n$ is $2r$ for some $r$, and $f(r) = n$), so it is a bijection from $\mathbb{N}$ onto the evens. Likewise $g(k) = 2k + 1$ is a bijection onto the odd numbers: $2a + 1 = 2b + 1 \Rightarrow a = b$, and an odd $n = 2k + 1$ equals $g(k)$.
-/
