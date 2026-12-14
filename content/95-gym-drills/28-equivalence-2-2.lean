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
id: gym-drills.equivalence-2-2
title: An equivalence in 3 propositions (2)
difficulty: 2
tags: logic
---
-/

/-- For all propositions $p, q, r$: $((\neg r \land p) \lor q) \leftrightarrow (\neg (p \to r) \lor q)$. -/
theorem drill_equivalence_2_2 (p q r : Prop) : ((¬r ∧ p) ∨ q) ↔ (¬(p → r) ∨ q) := by
  hint (hidden := true) "Compare truth tables: find the assignments where each side is true."
  hint (hidden := true) "This is a propositional tautology; `tauto` proves those."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# On paper
Write $x'$ for "$x$ is false". Evaluating both sides in all 8 assignments of truth values, each side is true exactly in the cases $pq'r'$, $p'qr'$, $pqr'$, $p'qr$, $pqr$. So the two sides always have the same truth value, which is what $\leftrightarrow$ asserts.
-/
