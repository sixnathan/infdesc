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
id: gym-book-3.coprime-to-something
title: "Every integer is coprime to something"
difficulty: 1
tags: number-theory gcd
---
-/

/-- True or false: there is an integer that is not coprime to any integer. It is false. (Book, Exercise 7.E.17) -/
theorem book3_coprime_to_something : ¬ ∃ a : ℤ, ∀ b : ℤ, Int.gcd a b ≠ 1 := by
  hint (hidden := true) "Every integer is coprime to $1$."
  hint (hidden := true) "`Int.gcd_one_right a : Int.gcd a 1 = 1`."
  hint (hidden := true) "Try `rintro ⟨a, h⟩`."
  rintro ⟨a, h⟩
  exact h 1 (Int.gcd_one_right a)

/-!
# On paper
Let $a \in \mathbb{Z}$. The only divisors of $1$ are $\pm 1$, so every common divisor of $a$ and $1$ is $\pm 1$ and
$\gcd(a, 1) = 1$. Thus every integer is coprime to $1$, and the statement is false.
-/
