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
id: gym-book-1.digit-sum-three
title: "Divisibility by 3 and digit sums"
difficulty: 3
tags: strong-induction divisibility
needs: strong-induction functions
---

# Intro

`digitSum n` is the sum of the base-10 digits of $n$: the last digit `n % 10` plus the digit sum of `n / 10`.
-/

/-- The sum of the base-10 digits of `n`. -/
def digitSum (n : ℕ) : ℕ := if n < 10 then n else n % 10 + digitSum (n / 10)
decreasing_by omega

/-- A natural number $n$ is divisible by $3$ if and only if the sum of its base-10 digits is divisible by $3$. (Book, Exercise 1.1.32) -/
theorem book1_digit_sum_three (n : ℕ) : 3 ∣ n ↔ 3 ∣ digitSum n := by
  hint (hidden := true) "Prove the stronger fact that $n$ and its digit sum leave the same remainder mod $3$, by strong induction on $n$: $n = 10 \\cdot (n / 10) + n \\% 10$ and $10 ≡ 1 \\pmod 3$."
  hint (hidden := true) "In the induction step, `rw [digitSum]` unfolds one step; split on `n < 10` and use `ite_eq_left` / `ite_eq_right`. `omega` handles the remainders."
  hint (hidden := true) "Try `have key : ∀ n, digitSum n % 3 = n % 3`."
  have key : ∀ n, digitSum n % 3 = n % 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [digitSum]
      by_cases h : n < 10
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        have := ih (n / 10) (by omega)
        omega
  have := key n
  omega

/-!
# On paper
We show by strong induction that $s(n) \equiv n \pmod 3$, where $s(n)$ is the digit sum. If $n < 10$ then $s(n) = n$. Otherwise write $n = 10m + d$ with $d$ the last digit and $m < n$; then $s(n) = d + s(m)$. By the induction hypothesis $s(m) \equiv m$, so
$$s(n) = d + s(m) \equiv d + m \equiv d + 10m = n \pmod 3,$$
using $10 \equiv 1 \pmod 3$. Hence $n$ and $s(n)$ have the same remainder mod $3$, and in particular one is divisible by $3$ exactly when the other is.
-/
