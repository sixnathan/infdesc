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
id: gym-book-2.fifth-powers
title: When is n⁵ less than 5ⁿ?
difficulty: 3
tags: induction inequalities
needs: strong-induction
---

# Intro

The exercise asks for all such $n$; the answer is $n \in \{0, 1\}$ or $n \ge 6$.
-/

/-- For $n \in \mathbb{N}$: $n^5 < 5^n$ if and only if $n \le 1$ or $n \ge 6$. (Book, Exercise 4.E.10) -/
theorem gym_book2_fifth_powers (n : ℕ) : n ^ 5 < 5 ^ n ↔ n ≤ 1 ∨ 6 ≤ n := by
  hint (hidden := true) "Check $n \\le 5$ by hand. For $n \\ge 6$ induct from $6$: $(k+1)^5 \\le 5k^5$ when $k \\ge 6$, since $(7/6)^5 < 5$."
  hint (hidden := true) "For the step, prove `(k + 1) ^ 5 < 5 * k ^ 5` from `6 ≤ k` with `nlinarith`, giving it the products it needs."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    interval_cases n <;> norm_num at h
  · rintro (h | h)
    · interval_cases n <;> norm_num
    · induction n, h using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk2 : (k + 1) ^ 5 < 5 * k ^ 5 := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
          nlinarith [pow_nonneg (Nat.zero_le j) 2, pow_nonneg (Nat.zero_le j) 3,
            pow_nonneg (Nat.zero_le j) 4, pow_nonneg (Nat.zero_le j) 5]
        have h5 : 5 ^ (k + 1) = 5 ^ k * 5 := pow_succ 5 k
        linarith

/-!
# On paper
Checking directly: $0 < 1$, $1 < 5$, but $32 \ge 25$, $243 \ge 125$, $1024 \ge 625$ and $3125 \ge 3125$, so $n = 2, \dots, 5$ fail. For $n \ge 6$ we induct: $6^5 = 7776 < 15625 = 5^6$. If $k \ge 6$ and $k^5 < 5^k$, then since $1 + 1/k \le 7/6$ and $(7/6)^5 < 5$,
$$(k+1)^5 = k^5 (1 + 1/k)^5 < 5k^5 < 5 \cdot 5^k = 5^{k+1}.$$
-/
