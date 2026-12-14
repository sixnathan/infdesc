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
id: gym-book-3.trinomial-divisibility
title: "a!·b!·c! divides (a+b+c)!"
difficulty: 2
tags: combinatorics factorial
---
-/

open Nat

/-- For $a, b, c \in \mathbb{N}$, $(a + b + c)!$ is divisible by $a! \cdot b! \cdot c!$. (Book, Exercise 8.1.46) -/
theorem book3_trinomial_divisibility (a b c : ℕ) : a ! * b ! * c ! ∣ (a + b + c)! := by
  hint (hidden := true) "The quotient counts the ways to split $a + b + c$ items into groups of sizes $a, b, c$. Algebraically it is $\\binom{a+b}{a}\\binom{a+b+c}{c}$: do two binomial steps."
  hint (hidden := true) "`Nat.factorial_mul_factorial_dvd_factorial_add i j : i ! * j ! ∣ (i + j)!`, used twice, with `Nat.mul_dvd_mul_right` and `dvd_trans`."
  hint (hidden := true) "Try `exact dvd_trans (Nat.mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add a b) _) (Nat.factorial_mul_factorial_dvd_factorial_add (a + b) c)`."
  exact dvd_trans (Nat.mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add a b) _)
    (Nat.factorial_mul_factorial_dvd_factorial_add (a + b) c)

/-!
# On paper
Let $T$ be the number of ordered partitions $(A, B, C)$ of $[a+b+c]$ with sizes $a, b, c$. Ordering $[a+b+c]$ by listing $A$,
then $B$, then $C$, each in some order, gives every one of the $(a+b+c)!$ orderings exactly once, so
$(a+b+c)! = T \cdot a!\,b!\,c!$. Hence $a!\,b!\,c! \mid (a+b+c)!$.
-/
