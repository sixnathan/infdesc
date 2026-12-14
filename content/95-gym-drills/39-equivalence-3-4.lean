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
id: gym-drills.equivalence-3-4
title: An equivalence in 4 propositions (4)
difficulty: 3
tags: logic
---
-/

/-- For all propositions $p, q, r, s$: $(\neg ((\neg p \leftrightarrow r) \to q) \leftrightarrow \neg s) \leftrightarrow (s \leftrightarrow (q \lor (r \leftrightarrow p)))$. -/
theorem drill_equivalence_3_4 (p q r s : Prop) : (¬((¬p ↔ r) → q) ↔ ¬s) ↔ (s ↔ (q ∨ (r ↔ p))) := by
  hint (hidden := true) "Compare truth tables: find the assignments where each side is true."
  hint (hidden := true) "This is a propositional tautology; `tauto` proves those."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# On paper
Write $x'$ for "$x$ is false". Evaluating both sides in all 16 assignments of truth values, each side is true exactly in the cases $pq'r's'$, $p'q'rs'$, $p'q'r's$, $p'qr's$, $pqr's$, $pq'rs$, $p'qrs$, $pqrs$. So the two sides always have the same truth value, which is what $\leftrightarrow$ asserts.
-/
