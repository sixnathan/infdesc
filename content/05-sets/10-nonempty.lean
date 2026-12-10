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
id: sets.nonempty
title: Inhabited sets
new_definitions: Set.Nonempty
blocked_theorems: Set.Nonempty.mono Set.MapsTo.nonempty
---

# Intro

A set is *inhabited* when it has at least one element. Lean calls this `A.Nonempty`, and by
definition it means `∃ x, x ∈ A`.

So the Chapter 1 strategies for `∃` apply: to *use* `h : S.Nonempty`, take out a witness with
`obtain ⟨y, hy⟩ := h`; to *prove* `T.Nonempty`, give an element `t` with `use t`.
-/

/-- If $A$ is inhabited and $A \subseteq B$, then $B$ is inhabited. -/
theorem sets_nonempty {α : Type} (A B : Set α) (hA : A.Nonempty) (h : A ⊆ B) : B.Nonempty := by
  hint "To show that `B` has an element, you need an element to offer. Where can you get one?"
  hint (hidden := true) "First get your hands on an element of `A`, from `hA`."
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := hA`."
  obtain ⟨x, hx⟩ := hA
  hint "Which element of `B` can you offer?"
  hint (hidden := true) "That same `x` lives in `B`. Offer it as the witness with `use x`."
  use x
  hint "Which hypothesis takes `x ∈ A` to `x ∈ B`?"
  hint (hidden := true) "`exact h hx`."
  exact h hx

/-!
# Conclusion

In Lean, inhabited (`Set.Nonempty`) and "not empty" (`A ≠ ∅`) are different statements, though
they are equivalent by classical logic.
-/
