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
difficulty: 1
tags: logic
---
-/

/-- For all propositions $p, q, r$: $(\neg q \land \neg (p \lor \neg r)) \to (q \to \neg p)$. -/
theorem drill_implication_1_1 (p q r : Prop) : (¬q ∧ ¬(p ∨ ¬r)) → (q → ¬p) := by
  hint (hidden := true) "Find all assignments of truth values that make the hypothesis true, and check the conclusion in each."
  hint (hidden := true) "This is a propositional tautology; `tauto` proves those."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# On paper
Write $x'$ for "$x$ is false". Assume the hypothesis $\neg q \land \neg (p \lor \neg r)$. Checking the 8 assignments of truth values, it holds only in the case $p'q'r$. In each of these the conclusion $q \to \neg p$ is true (evaluate it directly), so the implication holds in every case.
-/
