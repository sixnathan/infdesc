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
id: gym-book-2.alternating-binomial
title: Alternating binomial sum
difficulty: 2
tags: induction binomial
---

# Intro

For $n = 0$ the sum is $1$, so the statement needs $n \ge 1$.
-/

/-- For all $n \ge 1$, $\sum_{i=0}^{n} (-1)^i \binom{n}{i} = 0$. (Book, Exercise 4.2.19) -/
theorem gym_book2_alternating_binomial (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * n.choose i = 0 := by
  hint (hidden := true) "Expand $(-1 + 1)^n$ with the binomial theorem."
  hint (hidden := true) "`add_pow x y n : (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * n.choose m`."
  hint (hidden := true) "Try `have h := add_pow (-1 : ℤ) 1 n`."
  have h := add_pow (-1 : ℤ) 1 n
  simp only [one_pow, mul_one] at h
  rw [← h]
  norm_num
  omega

/-!
# On paper
By the binomial theorem with $x = -1$ and $y = 1$,
$$\sum_{i=0}^{n} (-1)^i \binom{n}{i} = \sum_{i=0}^{n} \binom{n}{i} (-1)^i 1^{n-i} = (-1 + 1)^n = 0^n,$$
and $0^n = 0$ because $n \ge 1$.
-/
