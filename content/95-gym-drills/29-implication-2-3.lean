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
id: gym-drills.implication-2-3
title: An implication in 3 propositions (3)
disabled_tactics: tauto
difficulty: 2
tags: logic contradiction
needs: propositional
---
-/

/-- For all propositions $p, q, r$: $(\neg (q \to (\neg p \to r))) \to ((r \land \neg r) \lor q)$. -/
theorem drill_implication_2_3 (p q r : Prop) : (¬(q → (¬p → r))) → ((r ∧ ¬r) ∨ q) := by
  hint (hidden := true) "$r \\land \\neg r$ can never hold, so aim for the right side, `q`."
  intro h
  right
  hint (hidden := true) "Suppose `q` were false. Then `h` is contradicted: an implication from `q` holds."
  by_contra hq
  apply h
  intro hq'
  exact absurd hq' hq

/-!
# On paper
Assume $\neg (q \to (\neg p \to r))$. We show $q$, the right side of the conclusion. Suppose $q$ is false. Then $q \to (\neg p \to r)$ holds, because its premise $q$ never holds, and this contradicts the hypothesis. So $q$ is true.
-/
