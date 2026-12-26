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
id: gym-book-2.integers-no-least
title: Well-ordering fails for ℤ
difficulty: 1
tags: well-ordering true-false
needs: strong-induction sets
---
-/

/-- Not every inhabited subset of $\mathbb{Z}$ has a least element. (Book, Exercise 4.E.31) -/
theorem gym_book2_integers_no_least :
    ¬ ∀ S : Set ℤ, S.Nonempty → ∃ m ∈ S, ∀ s ∈ S, m ≤ s := by
  hint (hidden := true) "Take $S = \\mathbb{Z}$ itself: $m - 1 < m$."
  hint (hidden := true) "Try `intro h` and then `obtain ⟨m, -, hmin⟩ := h Set.univ ⟨0, trivial⟩`."
  intro h
  obtain ⟨m, -, hmin⟩ := h Set.univ ⟨0, trivial⟩
  have h2 := hmin (m - 1) trivial
  linarith

/-!
# On paper
False. $\mathbb{Z}$ itself is inhabited, but if $m$ were a least integer then $m - 1 \in \mathbb{Z}$ and $m - 1 < m$, a contradiction.
-/
