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
difficulty: 2
tags: logic
---
-/

/-- For all propositions $p, q, r$: $(\neg (q \to (\neg p \to r))) \to ((r \land \neg r) \lor q)$. -/
theorem drill_implication_2_3 (p q r : Prop) : (¬(q → (¬p → r))) → ((r ∧ ¬r) ∨ q) := by
  hint (hidden := true) "Find all assignments of truth values that make the hypothesis true, and check the conclusion in each."
  hint (hidden := true) "This is a propositional tautology; `tauto` proves those."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# On paper
Write $x'$ for "$x$ is false". Assume the hypothesis $\neg (q \to (\neg p \to r))$. Checking the 8 assignments of truth values, it holds only in the case $p'qr'$. In each of these the conclusion $(r \land \neg r) \lor q$ is true (evaluate it directly), so the implication holds in every case.
-/
