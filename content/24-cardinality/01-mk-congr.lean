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
id: cardinality.mk-congr
title: Same size, by bijection
new_definitions: Cardinal.mk Equiv
new_theorems: Cardinal.mk_congr
---

# Intro

For a type `α`, `#α` is its **cardinality**, a *cardinal number*. Type `#` normally; it is
available after `open Cardinal`, which every level here does for you.

Two types have the same cardinality exactly when there is a bijection between them. In Lean, a
bijection packaged together with its inverse is an `Equiv`, written `α ≃ β` (type `\equiv`).
The theorem

    Cardinal.mk_congr (e : α ≃ β) : #α = #β

turns such an equivalence into an equality of cardinals.
-/

open Cardinal

/-- If there is a bijection $\alpha \to \beta$, then $|\alpha| = |\beta|$. -/
theorem cardinality_mk_congr {α β : Type} (e : α ≃ β) : #α = #β := by
  hint "Which theorem turns an equivalence into an equality of cardinals?"
  hint (hidden := true) "Type `exact Cardinal.mk_congr e` (since `Cardinal` is open, `exact
    mk_congr e` also works)."
  exact Cardinal.mk_congr e

/-!
# Conclusion

Equality of cardinals is an honest equality, so `rw` can use it like any other equation.
-/
