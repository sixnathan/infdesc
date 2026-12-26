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
id: gym-book-3.divisible-by-eleven
title: "Divisibility by 11"
difficulty: 2
tags: modular digits number-theory
needs: modular
---

# Intro
A number with digits $d_r \cdots d_1 d_0$ is $\sum_{i=0}^{r} d_i 10^i$; the digits are given by a function $d$ (the proof does not need $d_i < 10$).
-/

open Finset

/-- If the decimal expansion of $n$ is $d_r \cdots d_1 d_0$, then $11 \mid n$ if and only if $11 \mid d_0 - d_1 + d_2 - \cdots + (-1)^r d_r$. (Book, Exercise 7.3.55) -/
theorem book3_divisible_by_eleven (r : ℕ) (d : ℕ → ℕ) :
    (11 : ℤ) ∣ ∑ i ∈ range (r + 1), (d i : ℤ) * 10 ^ i ↔
      (11 : ℤ) ∣ ∑ i ∈ range (r + 1), (-1) ^ i * (d i : ℤ) := by
  hint (hidden := true) "$10 \\equiv -1 \\pmod{11}$, so $11 \\mid 10^i - (-1)^i$ for every $i$. Hence $11$ divides the difference of the two sums, and so divides one iff it divides the other."
  hint (hidden := true) "`sub_dvd_pow_sub_pow 10 (-1) i` gives `10 - -1 ∣ 10 ^ i - (-1) ^ i`; combine the terms with `Finset.sum_sub_distrib` and `Finset.dvd_sum`."
  hint (hidden := true) "Try `have key : (11 : ℤ) ∣ ∑ i ∈ range (r + 1), (d i : ℤ) * 10 ^ i - ∑ i ∈ range (r + 1), (-1) ^ i * (d i : ℤ) := by`."
  have key : (11 : ℤ) ∣ ∑ i ∈ range (r + 1), (d i : ℤ) * 10 ^ i
      - ∑ i ∈ range (r + 1), (-1) ^ i * (d i : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h := sub_dvd_pow_sub_pow (10 : ℤ) (-1) i
    norm_num at h
    rw [show (d i : ℤ) * 10 ^ i - (-1) ^ i * d i = d i * (10 ^ i - (-1) ^ i) by ring]
    exact Dvd.dvd.mul_left h _
  constructor
  · intro h
    have := dvd_sub h key
    rw [sub_sub_cancel] at this
    exact this
  · intro h
    have := dvd_add key h
    rw [sub_add_cancel] at this
    exact this

/-!
# On paper
Since $10 \equiv -1 \pmod{11}$, we get $10^i \equiv (-1)^i$ for each $i$, so
$n = \sum d_i 10^i \equiv \sum (-1)^i d_i \pmod{11}$. Two congruent integers are either both divisible by $11$ or
both not: if $11 \mid a - b$, then $11 \mid a$ iff $11 \mid b$. Hence $11 \mid n$ iff $11$ divides the alternating digit sum.
-/
