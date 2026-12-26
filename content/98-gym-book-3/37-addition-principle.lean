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
id: gym-book-3.addition-principle
title: "The addition principle"
difficulty: 3
tags: counting finite-sets
needs: counting
goal_form: intro hU hV0 hV n
---
-/

open Finset

/-- Let $U_0, U_1, \dots$ be pairwise disjoint finite sets, and let $V_0 = \varnothing$ and $V_{i+1} = V_i \cup U_i$, so that $V_n = U_0 \cup \dots \cup U_{n-1}$. Then $|V_n| = \sum_{i<n} |U_i|$. (Book, Exercise 8.1.27) -/
theorem book3_addition_principle {α : Type} [DecidableEq α] (U V : ℕ → Finset α) :
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) → V 0 = ∅ → (∀ i, V (i + 1) = V i ∪ U i) → ∀ n : ℕ, ((V n).card = ∑ i ∈ range n, (U i).card) := by
  hint (hidden := true) "Try `intro hU hV0 hV n`."
  intro hU hV0 hV n
  hint (hidden := true) "`Finset.disjoint_left : Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t` turns disjointness into a statement about elements."
  hint (hidden := true) "First show, by induction on $n$, that every element of $V_n$ lies in some $U_i$ with $i < n$. Then induct on $n$ again: $V_n$ and $U_n$ are disjoint, so the addition principle applies."
  hint (hidden := true) "Try `have hmem : ∀ n, ∀ x ∈ V n, ∃ i < n, x ∈ U i := by`."
  have hmem : ∀ n, ∀ x ∈ V n, ∃ i < n, x ∈ U i := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [hV0] at hx
      simp at hx
    | succ n ih =>
      intro x hx
      rw [hV, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨i, hi, hxi⟩ := ih x hx
        exact ⟨i, by omega, hxi⟩
      · exact ⟨n, by omega, hx⟩
  induction n with
  | zero =>
    rw [hV0]
    simp
  | succ n ih =>
    have hd : Disjoint (V n) (U n) := by
      rw [Finset.disjoint_left]
      intro x hx hxn
      obtain ⟨i, hi, hxi⟩ := hmem n x hx
      have h := hU i n (by omega)
      rw [Finset.disjoint_left] at h
      exact h hxi hxn
    rw [hV, Finset.card_union_of_disjoint hd, ih, Finset.sum_range_succ]

/-!
# On paper
First, every element of $V_n$ lies in some $U_i$ with $i < n$: by induction, as $V_0$ is empty and an element of
$V_{n+1} = V_n \cup U_n$ is in $V_n$ or in $U_n$. Now induct on $n$. For $n = 0$ both sides are $0$. Suppose the formula holds
for $n$. The sets $V_n$ and $U_n$ are disjoint: an element of both would lie in $U_i \cap U_n$ for some $i < n$, which is empty
as $i \neq n$. By the addition principle for two disjoint sets and the induction hypothesis,
$|V_{n+1}| = |V_n| + |U_n| = \sum_{i<n+1} |U_i|$.
-/
