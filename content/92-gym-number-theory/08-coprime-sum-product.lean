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
id: gym-number-theory.coprime-sum-product
title: "Sum and product"
difficulty: 2
tags: gcd
---
-/

/-- If $\gcd(a, b) = 1$ then $\gcd(a + b, ab) = 1$. -/
theorem gym_nt_coprime_sum_product (a b : ℕ) (h : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  hint (hidden := true) "It suffices that $a + b$ is coprime to $a$ and to $b$ separately; and $\\gcd(a + b, a) = \\gcd(b, a)$."
  hint (hidden := true) "`Nat.Coprime.mul_right` splits the product; `Nat.coprime_self_add_left` and `Nat.coprime_add_self_left` remove the extra summand."
  hint (hidden := true) "Try `apply Nat.Coprime.mul_right`."
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_self_add_left]
    exact h.symm
  · rw [Nat.coprime_add_self_left]
    exact h

/-!
# On paper
Suppose a prime $p$ divides both $a + b$ and $ab$. By Euclid's lemma $p \mid a$ or $p \mid b$. If $p \mid a$
then $p \mid (a + b) - a = b$, so $p$ divides $\gcd(a, b) = 1$, impossible; the case $p \mid b$ is
symmetric. So no prime divides both numbers, and their gcd is $1$.
-/
