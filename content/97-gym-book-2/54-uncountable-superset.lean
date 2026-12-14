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
id: gym-book-2.uncountable-superset
title: An uncountable subset
difficulty: 1
tags: countability
---
-/

/-- If a set $X$ has an uncountable subset, then $X$ is uncountable. (Book, Exercise 6.2.24) -/
theorem gym_book2_uncountable_superset {X : Type*} (A : Set X) (hA : ¬ A.Countable) :
    ¬ Countable X := by
  hint (hidden := true) "Contrapositive: every subset of a countable set is countable."
  hint (hidden := true) "`Set.to_countable A : A.Countable` when `X` is countable."
  hint (hidden := true) "Try `intro h` and then `exact hA (Set.to_countable A)`."
  intro h
  exact hA (Set.to_countable A)

/-!
# On paper
Suppose $X$ were countable, with an injection $g : X \to \mathbb{N}$. Its restriction to $A$ is still injective, so $A$ would be countable, a contradiction. Hence $X$ is uncountable.
-/
