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
id: gym-book-4.divisibility-extremes
title: "The bottom and top of divisibility"
difficulty: 2
tags: divisibility orders
needs: division
---
-/

/-- In $(\mathbb{N}, \mid)$, $1$ is the least element and $0$ is the greatest: $1 \mid n$ and $n \mid 0$ for all $n$, and these are the only such elements. (Book, Exercise 12.1.9) -/
theorem book4_divisibility_extremes : (∀ n : ℕ, 1 ∣ n) ∧ (∀ n : ℕ, n ∣ 0) ∧
    (∀ m : ℕ, (∀ n, m ∣ n) → m = 1) ∧ (∀ m : ℕ, (∀ n, n ∣ m) → m = 0) := by
  hint (hidden := true) "Uniqueness: a least element divides $1$; a greatest element $m$ is divisible by $m + 1$, which is impossible unless $m = 0$."
  hint (hidden := true) "`one_dvd`, `dvd_zero`, `Nat.dvd_one`, and `Nat.le_of_dvd : 0 < n → m ∣ n → m ≤ n`."
  hint (hidden := true) "Try `refine ⟨fun n => one_dvd n, fun n => dvd_zero n, fun m h => Nat.dvd_one.mp (h 1), fun m h => ?_⟩`."
  refine ⟨fun n => one_dvd n, fun n => dvd_zero n, fun m h => Nat.dvd_one.mp (h 1), fun m h => ?_⟩
  by_contra hm
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (h (m + 1))
  omega

/-!
# On paper
Every $n$ is $1 \cdot n$, so $1 \mid n$; and $0 = n \cdot 0$, so $n \mid 0$. If $m \mid n$ for all $n$, then $m \mid 1$, so $m = 1$. If $n \mid m$ for all $n$ but $m \ne 0$, then $m + 1 \mid m$ with $m > 0$ forces $m + 1 \le m$, a contradiction; so $m = 0$.
-/
