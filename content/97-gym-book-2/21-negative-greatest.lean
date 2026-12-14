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
id: gym-book-2.negative-greatest
title: Negative integers have a greatest
difficulty: 2
tags: induction well-ordering true-false
---
-/

/-- True or false: every inhabited subset of $\mathbb{Z}^-$ (the negative integers) has a greatest element. True. (Book, Exercise 4.E.32) -/
theorem gym_book2_negative_greatest :
    ∀ S : Set ℤ, (∀ z ∈ S, z < 0) → S.Nonempty → ∃ m ∈ S, ∀ s ∈ S, s ≤ m := by
  hint (hidden := true) "Negate: $\\{k \\in \\mathbb{N} \\mid -k \\in S\\}$ is an inhabited set of naturals, so it has a least element $k$; then $-k$ is greatest in $S$."
  hint (hidden := true) "`(wellFounded_lt (α := ℕ)).has_min T hT` gives a `k ∈ T` with no element of `T` below it. Relate `s` and `-s` with `Int.natAbs`."
  hint (hidden := true) "Try `intro S hneg hne` and then `obtain ⟨z0, hz0⟩ := hne`."
  intro S hneg hne
  obtain ⟨z0, hz0⟩ := hne
  have habs : ∀ z ∈ S, ((z.natAbs : ℕ) : ℤ) = -z := by
    intro z hz
    have := hneg z hz
    omega
  have hT : ∃ k : ℕ, k ∈ {k : ℕ | -(k : ℤ) ∈ S} := ⟨z0.natAbs, by
    show -((z0.natAbs : ℕ) : ℤ) ∈ S
    rw [habs z0 hz0, neg_neg]
    exact hz0⟩
  obtain ⟨k, hk, hmin⟩ := (wellFounded_lt (α := ℕ)).has_min _ hT
  refine ⟨-(k : ℤ), hk, fun s hs => ?_⟩
  have h0 := hmin s.natAbs (show -((s.natAbs : ℕ) : ℤ) ∈ S by rw [habs s hs, neg_neg]; exact hs)
  have h1 : ((k : ℕ) : ℤ) ≤ s.natAbs := by exact_mod_cast not_lt.mp h0
  have h2 := habs s hs
  linarith

/-!
# On paper
True. Let $S$ be an inhabited set of negative integers and $T = \{k \in \mathbb{N} \mid -k \in S\}$. If $z \in S$ then $-z \in T$, so $T$ is inhabited; by well-ordering it has a least element $k$. Then $-k \in S$, and for any $s \in S$ we have $-s \in T$, so $k \le -s$, that is, $s \le -k$. Hence $-k$ is the greatest element of $S$.
-/
