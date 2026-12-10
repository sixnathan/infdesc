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
id: countable.subset
title: Countable subsets
new_definitions: Set.Countable
new_theorems: Set.Countable.mono
---

# Intro

So far we asked whether a whole type is countable. For a *subset* `s : Set α` Lean writes
`s.Countable`. Closure property number one: a subset of a countable set is countable.

    Set.Countable.mono (h : s ⊆ t) (ht : t.Countable) : s.Countable

("mono" is short for *monotone*: smaller sets stay countable.)
-/

/-- A subset of a countable set is countable. -/
theorem countable_subset {α : Type} (s t : Set α) (ht : t.Countable) (h : s ⊆ t) :
    s.Countable := by
  hint "`s` sits inside a set you already know is countable. Which closure property fits?"
  hint (hidden := true) "`Set.Countable.mono` takes the inclusion first and the countable set
    second."
  hint (hidden := true) "Try `exact Set.Countable.mono h ht`."
  exact Set.Countable.mono h ht

/-!
# Conclusion

For example, the set of primes and the set of perfect squares are countable, being subsets
of `ℕ`.
-/
