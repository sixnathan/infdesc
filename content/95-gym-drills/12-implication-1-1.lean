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
id: gym-drills.implication-1-1
title: An implication in 3 propositions (1)
disabled_tactics: tauto
difficulty: 1
tags: logic negation
needs: propositional
---
-/

/-- For all propositions $p, q, r$: $(\neg q \land \neg (p \lor \neg r)) \to (q \to \neg p)$. -/
theorem drill_implication_1_1 (p q r : Prop) : (¬q ∧ ¬(p ∨ ¬r)) → (q → ¬p) := by
  hint (hidden := true) "Assume the hypothesis and `q`. The hypothesis already says something about `q`."
  intro h hq
  hint (hidden := true) "`h.1 : ¬q` and `hq : q` contradict each other."
  exact absurd hq h.1

/-!
# On paper
Assume $\neg q \land \neg (p \lor \neg r)$, and assume $q$. The first part of the hypothesis is $\neg q$, which contradicts $q$; from a contradiction anything follows, in particular $\neg p$.
-/
