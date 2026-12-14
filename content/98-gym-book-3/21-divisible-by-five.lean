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
id: gym-book-3.divisible-by-five
title: "Divisibility by 5"
difficulty: 1
tags: number-theory digits
---

# Intro
The final decimal digit of $n$ is $n \bmod 10$.
-/

/-- Let $n \in \mathbb{N}$. Then $5 \mid n$ if and only if the final digit of $n$ is $0$ or $5$. (Book, Exercise 7.3.54) -/
theorem book3_divisible_by_five (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  hint (hidden := true) "$n = 10q + d$ with $d$ the last digit; $5 \\mid 10q$, so $5 \\mid n$ iff $5 \\mid d$, and the digits divisible by $5$ are $0$ and $5$."
  hint (hidden := true) "This is linear arithmetic with remainders."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# On paper
Write $n = 10q + d$ where $d \in \{0, \dots, 9\}$ is the final digit. Since $5 \mid 10q$, we have $5 \mid n$ iff $5 \mid d$.
Among $0, \dots, 9$, the multiples of $5$ are exactly $0$ and $5$.
-/
