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
id: gym-logic.or-imp
title: Proof by cases, as a law
difficulty: 1
tags: logic
disabled_tactics: tauto
needs: propositional
---
-/

/-- $(p \lor q) \to r$ is equivalent to $(p \to r) \land (q \to r)$. -/
theorem gym_or_imp (p q r : Prop) : (p ∨ q → r) ↔ (p → r) ∧ (q → r) := by
  hint (hidden := true) "Left to right: a proof of `p` gives one of `p ∨ q`. Right to left: split the disjunction into cases."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    constructor
    · intro hp
      exact h (Or.inl hp)
    · intro hq
      exact h (Or.inr hq)
  · rintro ⟨hpr, hqr⟩ (hp | hq)
    · exact hpr hp
    · exact hqr hq

/-!
# On paper
($\Rightarrow$) Assume $(p \lor q) \to r$. If $p$, then $p \lor q$, so $r$; hence $p \to r$.
Likewise $q \to r$.

($\Leftarrow$) Assume $p \to r$ and $q \to r$, and suppose $p \lor q$. If $p$ holds, the first
implication gives $r$; if $q$ holds, the second does. Either way $r$.
-/
