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
id: gym-book-1.exactly-two-square-roots
title: "Exactly two square roots of 1"
difficulty: 2
tags: logic quantifiers reals
needs: numbers
---
-/

/-- There are exactly two real numbers $x$ with $x^2 = 1$: there are $a \ne b$ such that, for all $x$, $x^2 = 1$ if and only if $x = a$ or $x = b$. (Book, Exercise 1.E.10) -/
theorem book1_exactly_two_square_roots : ∃ a b : ℝ, a ≠ b ∧ ∀ x : ℝ, x ^ 2 = 1 ↔ x = a ∨ x = b := by
  hint (hidden := true) "$a = 1$, $b = -1$. For the hard direction, $x^2 = 1$ gives $(x - 1)(x + 1) = 0$."
  hint (hidden := true) "`mul_eq_zero.mp` splits the product into two cases."
  hint (hidden := true) "Try `refine ⟨1, -1, by norm_num, fun x ↦ ⟨fun h ↦ ?_, ?_⟩⟩`."
  refine ⟨1, -1, by norm_num, fun x ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h2 : (x - 1) * (x + 1) = 0 := by
      rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring, h]
      norm_num
    rcases mul_eq_zero.mp h2 with h1 | h1
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-!
# On paper
'Exactly two' means: there are $a \ne b$ with $p(a)$ and $p(b)$, and every $x$ with $p(x)$ is $a$ or $b$. Take $a = 1$, $b = -1$; they differ, and $1^2 = (-1)^2 = 1$. Conversely, if $x^2 = 1$ then $(x - 1)(x + 1) = x^2 - 1 = 0$, so $x - 1 = 0$ or $x + 1 = 0$, that is, $x = 1$ or $x = -1$.
-/
