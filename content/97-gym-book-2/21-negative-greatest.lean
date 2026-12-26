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
title: Sets of negative integers
difficulty: 2
tags: well-ordering induction
needs: strong-induction
goal_form: intro hneg k₀ hk₀
---
-/

/-- Let $S$ be a set of negative integers, inhabited by $-k_0$ for some $k_0 \in \mathbb{N}$. Then $S$ has a greatest element. (Book, Exercise 4.E.32) -/
theorem gym_book2_negative_greatest (S : Set ℤ) :
    (∀ z ∈ S, z < 0) → ∀ k₀ : ℕ, -(k₀ : ℤ) ∈ S → ∃ m ∈ S, ∀ s ∈ S, s ≤ m := by
  hint (hidden := true) "Try `intro hneg k₀ hk₀`."
  intro hneg k₀ hk₀
  hint (hidden := true) "Suppose there is no greatest element. Show by induction on $k \\in \\mathbb{N}$ that every $z \\in S$ has $z < -k$; then $-k_0 < -k_0$."
  hint (hidden := true) "Try `by_contra hne`, `push Not at hne`, then `have key : ∀ k : ℕ, ∀ z ∈ S, z < -(k : ℤ)`."
  hint (hidden := true) "In the step, some $s \\in S$ lies above $z$, and $s < -k$. Take `obtain ⟨s, hs, hzs⟩ := hne z hz`, then `have hs' := ih s hs` and `omega`."
  by_contra hne
  push Not at hne
  have key : ∀ k : ℕ, ∀ z ∈ S, z < -(k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have h := hneg z hz
      omega
    | succ k ih =>
      intro z hz
      obtain ⟨s, hs, hzs⟩ := hne z hz
      have hs' := ih s hs
      omega
  have h := key k₀ (-(k₀ : ℤ)) hk₀
  omega

/-!
# On paper
Suppose $S$ has no greatest element: every $z \in S$ has some $s \in S$ with $z < s$. We show by induction on $k \in \mathbb{N}$ that every $z \in S$ satisfies $z < -k$. For $k = 0$ this says the elements of $S$ are negative. Suppose every element of $S$ is below $-k$, so at most $-k - 1$, and let $z \in S$. Some $s \in S$ has $z < s \le -k - 1$, so $z < -(k + 1)$. Taking $k = k_0$ and $z = -k_0 \in S$ gives $-k_0 < -k_0$, a contradiction. This is the well-ordering principle turned upside down.
-/
