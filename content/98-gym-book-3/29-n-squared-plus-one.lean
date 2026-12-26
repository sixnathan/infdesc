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
id: gym-book-3.n-squared-plus-one
title: "n² + 1 and n⁴ + n² + 1"
difficulty: 2
tags: gcd number-theory
needs: division
---
-/

/-- For $n \in \mathbb{Z}$, $n^2 + 1$ is coprime to $n^4 + n^2 + 1$: every common divisor of them divides $1$. (Book, Exercise 7.E.26) -/
theorem book3_n_squared_plus_one (n : ℤ) :
    ∀ c : ℤ, c ∣ n ^ 2 + 1 → c ∣ n ^ 4 + n ^ 2 + 1 → c ∣ 1 := by
  hint (hidden := true) "$n^4 + n^2 + 1 = n^2(n^2 + 1) + 1$."
  hint (hidden := true) "A common divisor `c` divides `(n ^ 4 + n ^ 2 + 1) - n ^ 2 * (n ^ 2 + 1) = 1`."
  hint (hidden := true) "Try `intro c h1 h2`, then `have := dvd_sub h2 (Dvd.dvd.mul_left h1 (n ^ 2))`."
  intro c h1 h2
  have := dvd_sub h2 (Dvd.dvd.mul_left h1 (n ^ 2))
  hint (hidden := true) "Try `rw [show n ^ 4 + n ^ 2 + 1 - n ^ 2 * (n ^ 2 + 1) = 1 by ring] at this`."
  rw [show n ^ 4 + n ^ 2 + 1 - n ^ 2 * (n ^ 2 + 1) = 1 by ring] at this
  exact this

/-!
# On paper
Since $n^4 + n^2 + 1 = n^2(n^2 + 1) + 1$, any common divisor $c$ of $n^2 + 1$ and $n^4 + n^2 + 1$ divides
$(n^4 + n^2 + 1) - n^2(n^2 + 1) = 1$. So the gcd is $1$ for every $n$.
-/
