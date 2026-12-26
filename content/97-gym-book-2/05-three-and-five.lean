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
id: gym-book-2.three-and-five
title: Coins of 3 and 5
difficulty: 2
tags: induction frobenius
needs: numbers
---
-/

/-- A value of $7$ cannot be paid with coins worth $3$ and $5$, but every value $n \ge 8$ can. (Book, Exercise 4.3.10) -/
theorem gym_book2_three_and_five :
    (¬ ∃ a b : ℕ, 7 = 3 * a + 5 * b) ∧ ∀ n ≥ 8, ∃ a b : ℕ, n = 3 * a + 5 * b := by
  hint (hidden := true) "For $7$: $b$ can only be $0$ or $1$. For $n \\ge 8$: strong induction stepping back by $3$, or split on $n \\bmod 3$."
  hint (hidden := true) "If $n \\equiv 1 \\pmod 3$ use two $5$s, if $n \\equiv 2$ use one $5$, and fill the rest with $3$s."
  hint (hidden := true) "Try `constructor`."
  constructor
  · rintro ⟨a, b, h⟩
    omega
  · intro n hn
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h
    · exact ⟨n / 3, 0, by omega⟩
    · exact ⟨(n - 10) / 3, 2, by omega⟩
    · exact ⟨(n - 5) / 3, 1, by omega⟩

/-!
# On paper
If $7 = 3a + 5b$ then $b \le 1$; $b = 0$ gives $3a = 7$ and $b = 1$ gives $3a = 2$, both impossible.

Now let $n \ge 8$. If $n = 3q$, use $q$ threes. If $n = 3q + 1$ then $n \ge 10$, so $n = 3(q - 3) + 5 \cdot 2$ with $q \ge 3$. If $n = 3q + 2$ then $n = 3(q - 1) + 5$ with $q \ge 2$.
-/
