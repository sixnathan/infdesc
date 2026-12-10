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
id: propositional.contradiction
title: Spotting a contradiction
new_tactics: contradiction
---

# Intro

**Strategy (assuming a negation).** If you know both `p` and `¬p`, you have a contradiction,
and the proof is finished.

The `contradiction` tactic looks through your hypotheses for an obvious clash, such as some
`hp : p` next to `hnp : ¬p` (or a hypothesis `False`), and closes the goal if it finds one,
whatever the goal is.
-/

/-- From $p \wedge \neg p$, any $q$ follows. -/
theorem propositional_contradiction (p q : Prop) (h : p ∧ ¬p) : q := by
  hint "Look closely at `h`. What is inside it?"
  hint (hidden := true) "The clash is hidden inside `h`. Take it apart first."
  hint (hidden := true) "Try `obtain ⟨hp, hnp⟩ := h`."
  obtain ⟨hp, hnp⟩ := h
  hint "Do any of your hypotheses clash now?"
  hint (hidden := true) "`hp` and `hnp` contradict each other."
  hint (hidden := true) "Try `contradiction`."
  contradiction

/-!
# Conclusion

`contradiction` only finds clashes that are already sitting in the hypotheses. If you first
need to do some work to reach `False`, use `exfalso` (or `apply` a negation) instead.
-/
