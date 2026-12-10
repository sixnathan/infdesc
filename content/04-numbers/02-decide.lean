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
id: numbers.decide
title: Divisibility by computation
new_tactics: decide
new_definitions: Dvd
---

# Intro

**Definition (divisibility).** For integers `a` and `b`, we say `a` *divides* `b`, written
`a ∣ b`, if `b = a * k` for some integer `k`.

Be careful: the symbol is `∣` (type `\|` or `\mid`), not the ordinary bar `|`.

For specific small numbers, a statement like "3 does not divide 100" can be settled by a
finite computation. The `decide` tactic runs that computation: it proves any statement for
which Lean has a checking procedure and which comes out true.
-/

/-- $3$ does not divide $100$. -/
theorem numbers_decide : ¬ (3 : ℕ) ∣ 100 := by
  hint "This is a finite check about specific numbers. Which tactic from this level runs such a check?"
  hint (hidden := true) "Try `decide`."
  decide

/-!
# Conclusion

`decide` works for statements about specific numbers that are small enough to compute with:
equalities, inequalities, divisibility, and their combinations with ∧, ∨, ¬. It does not
work when variables are involved, or for real numbers.
-/
