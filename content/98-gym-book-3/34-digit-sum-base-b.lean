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
id: gym-book-3.digit-sum-base-b
title: "Digit sums modulo b − 1"
difficulty: 2
tags: modular digits number-theory
needs: modular
---

# Intro
$n = \sum_{i=0}^{r} d_i b^i$ with digits given by a function $d$; the proof works for any natural base $b$ and any digits.
-/

open Finset

/-- Let $n \geq 0$ have base-$b$ expansion $d_r \cdots d_1 d_0$. Then $n$ is congruent modulo $b - 1$ to the sum of its digits. Always. (Book, Exercise 7.E.31) -/
theorem book3_digit_sum_base_b (b r : ℕ) (d : ℕ → ℕ) :
    ∑ i ∈ range (r + 1), (d i : ℤ) * (b : ℤ) ^ i ≡ ∑ i ∈ range (r + 1), (d i : ℤ) [ZMOD (b : ℤ) - 1] := by
  hint (hidden := true) "$b \\equiv 1 \\pmod{b - 1}$, so $b^i \\equiv 1$: indeed $b - 1 \\mid b^i - 1$. Sum over the digits."
  hint (hidden := true) "Use the divisibility form, `Finset.sum_sub_distrib`, `Finset.dvd_sum`, and `sub_dvd_pow_sub_pow (b : ℤ) 1 i`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]`."
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have h := sub_dvd_pow_sub_pow (b : ℤ) 1 i
  rw [one_pow] at h
  rw [show (d i : ℤ) - d i * (b : ℤ) ^ i = -(d i * ((b : ℤ) ^ i - 1)) by ring]
  exact dvd_neg.mpr (Dvd.dvd.mul_left h _)

/-!
# On paper
For each $i$, $b^i - 1 = (b - 1)(b^{i-1} + \cdots + b + 1)$, so $b^i \equiv 1 \pmod{b - 1}$. Therefore
$n = \sum d_i b^i \equiv \sum d_i \cdot 1 = \sum d_i \pmod{b - 1}$. (For $b = 10$ this is the rule of nines.)
-/
