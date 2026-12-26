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
id: gym-logic.contrapositive-chain
title: A chain of implications
difficulty: 1
tags: logic
disabled_tactics: tauto
needs: propositional
goal_form: intro hpq hqr hnr
---
-/

/-- If $p \to q$ and $q \to r$, and $r$ fails, then $p$ fails. -/
theorem gym_contrapositive_chain (p q r : Prop) :
    (p → q) → (q → r) → ¬r → ¬p := by
  hint (hidden := true) "Try `intro hpq hqr hnr`."
  intro hpq hqr hnr
  hint (hidden := true) "Assume `p` and aim for a contradiction."
  intro hp
  hint (hidden := true) "Try `exact hnr (hqr (hpq hp))`."
  exact hnr (hqr (hpq hp))

/-!
# On paper
Suppose $p$. Then $q$ by the first hypothesis, so $r$ by the second, contradicting $\neg r$. Hence $\neg p$.
-/
