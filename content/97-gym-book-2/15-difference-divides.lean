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
id: gym-book-2.difference-divides
title: b − a divides bⁿ − aⁿ
difficulty: 2
tags: induction divisibility
needs: induction division
---
-/

/-- Let $a, b \in \mathbb{Z}$. Then $b - a$ divides $b^n - a^n$ for all $n \in \mathbb{N}$. (Book, Exercise 4.E.16) -/
theorem gym_book2_difference_divides (a b : ℤ) (n : ℕ) : b - a ∣ b ^ n - a ^ n := by
  hint (hidden := true) "Induct on $n$, using $b^{k+1} - a^{k+1} = b(b^k - a^k) + a^k(b - a)$."
  hint (hidden := true) "`dvd_add`, `dvd_mul_of_dvd_right` and `dvd_mul_left` finish the step."
  hint (hidden := true) "Try `induction n with | zero => simp | succ k ih => ...`."
  induction n with
  | zero => simp
  | succ k ih =>
    have h : b ^ (k + 1) - a ^ (k + 1) = b * (b ^ k - a ^ k) + a ^ k * (b - a) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih b) (dvd_mul_left (b - a) (a ^ k))

/-!
# On paper
By induction on $n$. For $n = 0$, $b^0 - a^0 = 0$ is divisible by anything. If $b - a \mid b^k - a^k$, then
$$b^{k+1} - a^{k+1} = b(b^k - a^k) + a^k(b - a)$$
is a sum of two multiples of $b - a$, so $b - a \mid b^{k+1} - a^{k+1}$.
-/
