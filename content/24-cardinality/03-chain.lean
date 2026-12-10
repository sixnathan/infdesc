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
id: cardinality.chain
title: Chaining bijections
---

# Intro

"Having the same cardinality" is an equivalence relation. In particular it is transitive and
symmetric: if `α` and `γ` are both in bijection with `β`, then `α` and `γ` have the same
cardinality.

On paper you would compose one bijection with the inverse of the other. In Lean you can let
cardinals do the work.
-/

open Cardinal

/-- If $|\alpha| = |\beta|$ and $|\gamma| = |\beta|$ by bijections, then $|\alpha| = |\gamma|$. -/
theorem cardinality_chain {α β γ : Type} (e₁ : α ≃ β) (e₂ : γ ≃ β) : #α = #γ := by
  hint "Each equivalence gives an equality of cardinals, and equalities can be rewritten with."
  hint (hidden := true) "Rewrite `#α` into `#β`: `rw [Cardinal.mk_congr e₁]`."
  rw [Cardinal.mk_congr e₁]
  hint (hidden := true) "Now `rw [Cardinal.mk_congr e₂]` rewrites `#γ` into `#β` and closes the
    goal."
  rw [Cardinal.mk_congr e₂]

/-!
# Conclusion

Working with `#α` instead of bijections hides the bookkeeping of composing and inverting
functions.
-/
