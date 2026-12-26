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
id: gym-book-1.square-mod-five
title: "Squares modulo 5"
difficulty: 2
tags: modular integers
needs: strong-induction
---
-/

/-- For every integer $n$, $n^2$ leaves remainder $0$, $1$ or $4$ when divided by $5$. (Book, Exercise 1.1.19) -/
theorem book1_square_mod_five (n : ℤ) : n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  hint (hidden := true) "Write $n = 5q + r$ with $0 ≤ r < 5$. Then $n^2 = 5(5q^2 + 2qr) + r^2$, so only $r^2$ matters: five cases."
  hint (hidden := true) "`Int.add_mul_emod_self_left` drops a multiple of $5$ inside `% 5`; `interval_cases r` gives the five cases."
  hint (hidden := true) "Try `obtain ⟨q, r, hr0, hr5, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 5 ∧ n = 5 * q + r := ⟨n / 5, n % 5, by omega, by omega, by omega⟩`."
  obtain ⟨q, r, hr0, hr5, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, by omega, by omega, by omega⟩
  have h : (5 * q + r) ^ 2 % 5 = r ^ 2 % 5 := by
    rw [show (5 * q + r) ^ 2 = r ^ 2 + 5 * (5 * q ^ 2 + 2 * q * r) by ring,
      Int.add_mul_emod_self_left]
  rw [h]
  interval_cases r <;> norm_num

/-!
# On paper
Divide $n$ by $5$: $n = 5q + r$ with $q \in \mathbb{Z}$ and $r \in \{0, 1, 2, 3, 4\}$. Then
$$n^2 = 25q^2 + 10qr + r^2 = 5(5q^2 + 2qr) + r^2,$$
so $n^2$ leaves the same remainder as $r^2$ on division by $5$. Checking the five cases,
$r^2 \in \{0, 1, 4, 9, 16\}$, whose remainders are $0, 1, 4, 4, 1$. In every case the remainder is $0$, $1$ or $4$. The proof is a disjunction proved by cases: each case proves one of the three disjuncts.
-/
