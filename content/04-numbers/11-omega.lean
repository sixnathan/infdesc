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
id: numbers.omega
title: Remainders
new_tactics: omega
blocked_theorems: Nat.odd_of_mod_four_eq_three
---

# Intro

**Division theorem.** For integers `a` and `b` with `b > 0`, there are unique integers `q`
and `r` with `a = q * b + r` and `0 ≤ r < b`. Lean writes `a / b` for the quotient `q` and
`a % b` for the remainder `r`.

The tactic `omega` proves goals about natural numbers and integers that use `+`, `-`,
multiplication by constants, `/` and `%` by constants, and comparisons. It is complete for
this kind of problem: if such a statement is true, `omega` proves it.

Informally: if `n` leaves remainder 3 on division by 4, then `n = 4q + 3 = 2(2q + 1) + 1` is
odd, so it leaves remainder 1 on division by 2.
-/

/-- If $n$ leaves remainder $3$ when divided by $4$, then it leaves remainder $1$ when divided
by $2$. -/
theorem numbers_omega (n : ℕ) (h : n % 4 = 3) : n % 2 = 1 := by
  hint "This is linear arithmetic with remainders: a job for `omega`."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

`omega` treats products of variables, like `x * y`, as unknown quantities, so it cannot do
non-linear reasoning. It also understands `a ∣ b` when `a` is a specific number.
-/
