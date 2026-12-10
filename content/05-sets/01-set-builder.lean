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
id: sets.set-builder
title: Set-builder notation
new_theorems: Set.mem_ofPred_eq
new_definitions: Set.ofPred
---

# Intro

The most common way to describe a set is by a property its elements share. The set of all `x`
of type `α` satisfying a property `P` is written `{x | P x}` (read "the set of `x` such that
`P x`").

By definition, an object `a` belongs to `{x | P x}` exactly when `P a` is true. Lean records this
as the theorem `Set.mem_ofPred_eq`, which says `(a ∈ {x | P x}) = P a`. Because it is an equation,
you can rewrite with it: `rw [Set.mem_ofPred_eq]` turns a goal `b ∈ {n | n > 3}` into `b > 3`.

Type `∈` as `\in`.
-/

/-- If `a` has property `P`, then `a ∈ {x | P x}`. -/
theorem sets_mem_ofPred {α : Type} (P : α → Prop) (a : α) (h : P a) : a ∈ {x | P x} := by
  hint "Membership in a set-builder set just means having the property. Which theorem in your
    inventory says so?"
  hint (hidden := true) "Rewrite the goal with `Set.mem_ofPred_eq`."
  hint (hidden := true) "Type `rw [Set.mem_ofPred_eq]`."
  rw [Set.mem_ofPred_eq]
  hint "Compare the goal with your hypotheses."
  hint (hidden := true) "The goal is exactly `h`: `exact h`."
  exact h

/-!
# Conclusion

Membership in `{x | P x}` is *by definition* the statement `P x`. In fact Lean sees through the
definition on its own, so `exact h` would have worked straight away; rewriting just makes the
step visible, which helps when proofs get longer.
-/
