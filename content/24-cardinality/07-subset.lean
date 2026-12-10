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
id: cardinality.subset
title: Subsets and chains of inequalities
new_theorems: Cardinal.mk_le_mk_of_subset
---

# Intro

A subset is no bigger than the set containing it (the inclusion is injective):

    Cardinal.mk_le_mk_of_subset (h : s ⊆ t) : #s ≤ #t

Here `#s` is the cardinality of the set `s`, viewed as a type.

The order on cardinals is transitive, so inequalities can be chained with `calc`:

    calc #s ≤ #t := proof1
      _ ≤ #u := proof2
-/

open Cardinal

/-- If $s \subseteq t$ and $|t| \le |u|$, then $|s| \le |u|$. -/
theorem cardinality_subset {α : Type} (s t u : Set α) (h₁ : s ⊆ t) (h₂ : #t ≤ #u) :
    #s ≤ #u := by
  hint "Go from `#s` to `#u` through an intermediate cardinal."
  hint (hidden := true) "Chain `#s ≤ #t` (from `h₁` and `Cardinal.mk_le_mk_of_subset`) and
    `#t ≤ #u` with `calc`."
  hint (hidden := true) "`calc #s ≤ #t := Cardinal.mk_le_mk_of_subset h₁`, then on the next line
    `_ ≤ #u := h₂`."
  calc #s ≤ #t := Cardinal.mk_le_mk_of_subset h₁
    _ ≤ #u := h₂

/-!
# Conclusion

`≤` on cardinals behaves like `≤` on numbers: reflexive, transitive, and (as you will see next)
antisymmetric.
-/
