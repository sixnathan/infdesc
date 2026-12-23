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
id: series.empty-sum
title: The empty sum
disabled_tactics: tauto constructor rfl
new_theorems: Finset.range_zero Finset.sum_empty
new_definitions: partialSum
---

# Intro

`partialSum a n` adds `a 0, …, a (n - 1)`. With `n = 0` there are no terms, and an empty sum
is `0`. In Lean: `Finset.range 0` is `∅` (`Finset.range_zero`), and a sum over `∅` is `0`
(`Finset.sum_empty`).
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- The partial sum of no terms is $0$. -/
theorem series_empty_sum (a : ℕ → ℝ) : partialSum a 0 = 0 := by
  hint "`partialSum` hides the sum. Make it visible."
  hint (hidden := true) "Try `unfold partialSum`."
  unfold partialSum
  hint "What is `Finset.range 0`, and what is a sum over it?"
  hint (hidden := true) "Rewrite with the two new lemmas, in turn."
  hint (hidden := true) "Try `rw [Finset.range_zero, Finset.sum_empty]`."
  rw [Finset.range_zero, Finset.sum_empty]

/-!
# On paper
The partial sum $s_0$ is a sum over the index set $\{k : k < 0\} = \emptyset$. A sum with no terms is $0$, so $s_0 = 0$.
-/
