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
id: gym-book-2.binomial-not-positive
title: Are binomial coefficients positive?
difficulty: 1
tags: induction binomial true-false
---
-/

/-- True or false: every binomial coefficient is positive. False: $\binom{n}{k} = 0$ when $k > n$. (Book, Exercise 4.E.25) -/
theorem gym_book2_binomial_not_positive : ¬ ∀ n k : ℕ, 0 < n.choose k := by
  hint (hidden := true) "Choose $k > n$, for instance $\\binom{0}{1}$."
  hint (hidden := true) "Try `intro h`, then `have h1 := h 0 1`."
  intro h
  have h1 := h 0 1
  simp at h1

/-!
# On paper
The statement is false. By definition $\binom{0}{1} = 0$ (there is no way to choose one element from the empty set), so not every binomial coefficient is positive.
-/
