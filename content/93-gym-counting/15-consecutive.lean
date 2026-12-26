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
id: gym-counting.consecutive
title: Two neighbours
difficulty: 3
tags: pigeonhole
needs: counting
goal_form: intro hS hc
---
-/

open Finset

/-- Any $n + 1$ numbers chosen from $\{0, 1, \ldots, 2n - 1\}$ include two consecutive ones. -/
theorem gym_consecutive (n : ℕ) (S : Finset ℕ) :
    S ⊆ range (2 * n) → S.card = n + 1 → ∃ a ∈ S, a + 1 ∈ S := by
  hint (hidden := true) "Try `intro hS hc`."
  intro hS hc
  hint (hidden := true) "Group the numbers into the $n$ pairs $\\{2q, 2q+1\\}$. With $n+1$ numbers, two land in the same pair. The pair of $x$ is $x / 2$."
  hint (hidden := true) "Apply `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` to `fun x => x / 2` from `S` to `range n`. Two different numbers with the same `x / 2` differ by 1: compare them with `by_cases`."
  hint (hidden := true) "Try `have hmaps : ∀ x ∈ S, x / 2 ∈ range n := by ...`."
  have hmaps : ∀ x ∈ S, x / 2 ∈ range n := by
    intro x hx
    have := mem_range.mp (hS hx)
    rw [mem_range]
    omega
  have hcard : (range n).card < S.card := by
    rw [card_range, hc]
    omega
  obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  by_cases hlt : x < y
  · refine ⟨x, hx, ?_⟩
    have : y = x + 1 := by omega
    rw [← this]
    exact hy
  · refine ⟨y, hy, ?_⟩
    have : x = y + 1 := by omega
    rw [← this]
    exact hx

/-!
# On paper
Split $\{0, \ldots, 2n-1\}$ into the $n$ pairs $\{2q, 2q+1\}$, $0 \le q < n$. The $n + 1$ chosen
numbers fall into these $n$ pairs, so by pigeonhole two different chosen numbers $x \ne y$ lie in
the same pair. A pair has only two elements, so $\{x, y\} = \{2q, 2q+1\}$, and the smaller one,
plus one, is the larger. The bound is sharp: the $n$ even numbers contain no two neighbours.
-/
