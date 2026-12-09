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
id: finite-sets.card-explicit
title: Counting by hand
new_definitions: Finset Finset.card
---

# Intro

A `Finset α` is a finite set of elements of `α`. You can write one down by listing its elements
between braces, just as on paper: `({2, 3, 5, 7} : Finset ℕ)`.

Its size, the number of distinct elements, is written `s.card` (read "the cardinality of `s`").
On paper this is `|s|`.

For a set given by an explicit list, Lean can simply count. Both `rfl` ("this holds by
computation") and `decide` will do it.
-/

/-- The set $\{2, 3, 5, 7\}$ has exactly $4$ elements. -/
theorem finite_sets_card_explicit : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by
  hint "Lean can count the elements of an explicit list itself. Try `rfl` (or `decide`)."
  rfl

/-!
# Conclusion

Counting by computation only works for sets written out explicitly. For sets like
`Finset.range n` (the numbers below a variable `n`) or for abstract sets you need theorems, which is
what the rest of this world is about.

Try `({1, 1, 2} : Finset ℕ).card` in your head: repeats do not count, so it is `2`.
-/
