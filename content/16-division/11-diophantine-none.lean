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
id: division.diophantine-none
title: An equation with no solutions
disabled_tactics: omega decide
---

# Intro

`norm_num` decides divisibility between specific numbers. `norm_num at h` turns a false
`h : (5 : ℤ) ∣ 7` into `False`, which closes the goal.

Type `\Z` for ℤ.
-/

/-- The equation $6x + 9y = 4$ has no integer solutions. -/
theorem division_diophantine_none : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 4 := by
  hint "The goal is a negation. Assume a solution exists."
  hint (hidden := true) "Try `rintro ⟨x, y, h⟩`."
  rintro ⟨x, y, h⟩
  hint "Whatever `x` and `y` are, what do you know about `6 * x + 9 * y`?"
  hint (hidden := true) "It is a multiple of `3`, so `3 ∣ 4`."
  hint (hidden := true) "Try `have h3 : (3 : ℤ) ∣ 4 := by use 2 * x + 3 * y; linarith`."
  have h3 : (3 : ℤ) ∣ 4 := by
    use 2 * x + 3 * y
    linarith
  hint "`h3` is false. Which tactic decides divisibility between numbers?"
  hint (hidden := true) "Try `norm_num at h3`."
  norm_num at h3

/-!
# Conclusion

In general a solution needs `gcd(a, b) ∣ c`. The last level shows that this is also enough.

# On paper

Suppose for contradiction that $6x + 9y = 4$ for some integers $x$ and $y$. Then
$4 = 3(2x + 3y)$, and $2x + 3y$ is an integer, so $3 \mid 4$. But $4 = 1 \cdot 3 + 1$ leaves
remainder $1$ on division by $3$, so $3 \nmid 4$, a contradiction. Hence the equation has no
integer solutions.
-/
