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
disabled_tactics: omega
difficulty: 1
tags: number-theory digits
---

# Intro
The final decimal digit of $n$ is $n \bmod 10$.
-/

/-- Let $n \in \mathbb{N}$. Then $5 \mid n$ if and only if the final digit of $n$ is $0$ or $5$. (Book, Exercise 7.3.54) -/
theorem book3_divisible_by_five (n : ℕ) : 5 ∣ n ↔ n % 10 = 0 ∨ n % 10 = 5 := by
  hint (hidden := true) "Split $n$ into its last digit and the rest: `Nat.div_add_mod n 10` says $10 \\cdot (n / 10) + n \\% 10 = n$."
  have e := Nat.div_add_mod n 10
  have h10 : 5 ∣ 10 * (n / 10) := Dvd.dvd.mul_right (by norm_num) _
  hint (hidden := true) "Since $5 \\mid 10q$, $5$ divides $n$ exactly when it divides the last digit."
  have key : 5 ∣ 10 * (n / 10) + n % 10 ↔ 5 ∣ n % 10 := Nat.dvd_add_right h10
  rw [e] at key
  rw [key]
  hint (hidden := true) "The last digit is less than $10$: check each of the ten digits."
  have hd : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  interval_cases n % 10 <;> norm_num

/-!
# On paper
Write $n = 10q + d$ where $d \in \{0, \dots, 9\}$ is the final digit. Since $5 \mid 10q$, we have $5 \mid n$ iff $5 \mid d$.
Among $0, \dots, 9$, the multiples of $5$ are exactly $0$ and $5$.
-/
