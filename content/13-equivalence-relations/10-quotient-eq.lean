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
id: equivalence-relations.quotient-eq
title: The quotient
new_definitions: Quotient
new_theorems: Quotient.sound Quotient.exact
blocked_theorems: Quotient.eq Quotient.eq'' Quotient.eq_iff_equiv
---

# Intro

The **quotient** of `X` by an equivalence relation is the set of its equivalence classes.
Lean has it built in. Its equivalence relations come packaged as a `Setoid X` (a relation
written `a ≈ b`, together with a proof that it is an equivalence), and the quotient is
`Quotient s`. The class of `a` is written `⟦a⟧` (type `\[[` and `\]]`).

The key facts say that the classes of `a` and `b` are equal exactly when `a ≈ b`:

    Quotient.sound : a ≈ b → ⟦a⟧ = ⟦b⟧
    Quotient.exact : ⟦a⟧ = ⟦b⟧ → a ≈ b

These are the quotient versions of the two levels about `cls`.
-/

/-- In the quotient, $[a] = [b]$ if and only if $a \approx b$. -/
theorem eqrel_quotient_eq {X : Type*} (s : Setoid X) (a b : X) :
    (⟦a⟧ : Quotient s) = ⟦b⟧ ↔ a ≈ b := by
  hint "An `↔` has two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Which of the new theorems goes from equal classes to `≈`?"
    hint (hidden := true) "Try `intro h` and then `exact Quotient.exact h`."
    intro h
    exact Quotient.exact h
  · hint "And which goes from `≈` to equal classes?"
    hint (hidden := true) "Try `intro h` and then `exact Quotient.sound h`."
    intro h
    exact Quotient.sound h

/-!
# Conclusion

In the quotient, equivalent elements have literally become equal. That is how `ZMod n` makes
`7 = 1` true in `ZMod 3`.
-/
