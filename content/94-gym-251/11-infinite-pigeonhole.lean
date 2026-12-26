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
id: gym-251.infinite-pigeonhole
title: Infinite pigeonhole
difficulty: 2
tags: quantifiers pigeonhole
needs: numbers
---
-/

/-- If every natural number is coloured red or blue, then one of the colours occurs infinitely often: for every $N$ there is $n \ge N$ of that colour. -/
theorem gym_251_infinite_pigeonhole (f : ℕ → Bool) :
    (∀ N, ∃ n ≥ N, f n = true) ∨ (∀ N, ∃ n ≥ N, f n = false) := by
  hint (hidden := true) "If both fail, each colour stops at some point. Look past both points."
  hint (hidden := true) "After `push Not at h`, take the two bounds and evaluate `f` at `max N₁ N₂`."
  hint (hidden := true) "Try `by_contra h`."
  by_contra h
  push Not at h
  obtain ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩ := h
  have a := h₁ (max N₁ N₂) (le_max_left _ _)
  have b := h₂ (max N₁ N₂) (le_max_right _ _)
  cases hf : f (max N₁ N₂)
  · exact b hf
  · exact a hf

/-!
# On paper
Suppose neither colour occurs infinitely often. Then there is $N_1$ with no red number $n \ge N_1$, and $N_2$ with no blue number $n \ge N_2$. Let $n = \max(N_1, N_2)$. Then $n \ge N_1$, so $n$ is not red, and $n \ge N_2$, so $n$ is not blue. But $n$ has one of the two colours, a contradiction.
-/
