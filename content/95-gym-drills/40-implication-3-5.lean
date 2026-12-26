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
id: gym-drills.implication-3-5
title: An implication in 4 propositions (5)
disabled_tactics: tauto
difficulty: 1
tags: logic
needs: propositional
---
-/

/-- For all propositions $p, q, r, s$: $((p \lor s) \land (\neg r \land p)) \to ((s \lor (q \to q)) \land \neg r)$. -/
theorem drill_implication_3_5 (p q r s : Prop) : ((p ∨ s) ∧ (¬r ∧ p)) → ((s ∨ (q → q)) ∧ ¬r) := by
  hint (hidden := true) "Two things to prove. Which parts of the hypothesis does each one need?"
  intro h
  constructor
  · hint (hidden := true) "`q → q` is always true."
    right
    intro hq
    exact hq
  · hint (hidden := true) "`¬r` is inside the hypothesis."
    exact h.2.1

/-!
# On paper
Assume $(p \lor s) \land (\neg r \land p)$. The first part of the conclusion holds whatever the hypothesis: $q \to q$ is always true, so $s \lor (q \to q)$ is. The second part, $\neg r$, is part of the hypothesis.
-/
