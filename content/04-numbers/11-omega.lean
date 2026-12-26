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
goal_form: intro h
---

# Intro

**Division theorem.** For integers `a` and `b > 0` there are unique integers `q`, `r` with
`a = q * b + r` and `0 ≤ r < b`. Lean writes `a / b` for `q` and `a % b` for `r`.

`omega` proves true goals (no quantifiers inside) about `ℕ` and `ℤ` built from `+`, `-`, comparisons, and
multiplication, `/` and `%` by constants.
-/

/-- If $n$ leaves remainder $3$ when divided by $4$, then it leaves remainder $1$ when divided
by $2$. -/
theorem numbers_omega (n : ℕ) :
    n % 4 = 3 → n % 2 = 1 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Only remainders by constants appear. Which tactic handles those?"
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

`omega` treats a product of variables like `x * y` as an unknown, so it does no non-linear
reasoning. It does understand `a ∣ b` for a specific `a`.

# On paper
Since $n$ leaves remainder $3$ on division by $4$, we have $n = 4q + 3$ for some natural number $q$. Then
$$n = 2(2q + 1) + 1,$$
with $2q + 1$ an integer and $0 \le 1 < 2$. By the uniqueness part of the division theorem, the remainder of $n$ on division by $2$ is $1$.
-/
