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
id: gym-book-1.unique-double-root
title: "A unique double root"
difficulty: 2
tags: logic uniqueness reals
needs: numbers
---
-/

/-- For each real number $a$, the equation $x^2 + 2ax + a^2 = 0$ has exactly one real solution $x$. (Book, Exercise 1.2.31(a)) -/
theorem book1_unique_double_root (a : ℝ) : ∃! x : ℝ, x ^ 2 + 2 * a * x + a ^ 2 = 0 := by
  hint (hidden := true) "The left side is $(x + a)^2$. Existence: $x = -a$. Uniqueness: a square is zero only if its base is."
  hint (hidden := true) "`pow_eq_zero_iff two_ne_zero` turns $(y + a)^2 = 0$ into $y + a = 0$."
  hint (hidden := true) "Try `refine ⟨-a, by ring, ?_⟩`."
  refine ⟨-a, by ring, ?_⟩
  intro y hy
  have h : (y + a) ^ 2 = 0 := by rw [← hy]; ring
  have h2 : y + a = 0 := (pow_eq_zero_iff two_ne_zero).mp h
  linarith

/-!
# On paper
We prove $\exists! x \in \mathbb{R},\ x^2 + 2ax + a^2 = 0$, which asks for a solution and a proof that any solution equals it.

Existence: $x = -a$ gives $a^2 - 2a^2 + a^2 = 0$.

Uniqueness: if $y^2 + 2ay + a^2 = 0$ then $(y + a)^2 = 0$, so $y + a = 0$, as a real number whose square is $0$ is $0$. Hence $y = -a$.
-/
