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
id: gym-book-3.determinant-one-coprime
title: "Determinant one gives coprime sums"
difficulty: 2
tags: gcd number-theory
needs: division
goal_form: intro h
---
-/

/-- Let $a, b, c, d \in \mathbb{Z}$ with $ad - bc = 1$. Then $a + b$ and $c + d$ are coprime: every common divisor of them divides $1$. (Book, Exercise 7.E.4) -/
theorem book3_determinant_one_coprime (a b c d : ℤ) :
    a * d - b * c = 1 → ∀ e : ℤ, e ∣ a + b → e ∣ c + d → e ∣ 1 := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Find a combination of $a + b$ and $c + d$ equal to $1$."
  hint (hidden := true) "$(a + b)d - (c + d)b = ad - bc$."
  hint (hidden := true) "Try `intro e h1 h2`, then `rw [← h, show a * d - b * c = (a + b) * d - (c + d) * b by ring]`."
  intro e h1 h2
  rw [← h, show a * d - b * c = (a + b) * d - (c + d) * b by ring]
  hint (hidden := true) "Try `exact dvd_sub (Dvd.dvd.mul_right h1 d) (Dvd.dvd.mul_right h2 b)`."
  exact dvd_sub (Dvd.dvd.mul_right h1 d) (Dvd.dvd.mul_right h2 b)

/-!
# On paper
We have $(a + b)d - (c + d)b = ad + bd - cb - db = ad - bc = 1$. So if $e$ divides both $a + b$ and $c + d$, it
divides $(a + b)d - (c + d)b = 1$. Hence the only common divisors are $\pm 1$, and $\gcd(a + b, c + d) = 1$.
-/
