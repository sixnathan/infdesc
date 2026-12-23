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
id: gym-logic.peirce
title: Peirce's law
difficulty: 2
tags: logic contradiction
disabled_tactics: tauto
---
-/

/-- $((p \to q) \to p) \to p$, for any propositions $p$ and $q$. -/
theorem gym_peirce (p q : Prop) : ((p → q) → p) → p := by
  hint (hidden := true) "Suppose $p$ fails. Then $p \\to q$ holds vacuously, and the hypothesis gives $p$ after all."
  hint (hidden := true) "Try `intro h`, then `by_contra hnp`."
  intro h
  by_contra hnp
  apply hnp
  apply h
  intro hp
  exact absurd hp hnp

/-!
# On paper
Assume $(p \to q) \to p$, and suppose for contradiction that $\neg p$. Then $p \to q$ holds: any
proof of $p$ contradicts $\neg p$, and from a contradiction $q$ follows. Applying the assumption to
$p \to q$ gives $p$, contradicting $\neg p$. Hence $p$.

Note that $q$ plays no role: the law is about $p$ alone, and it needs proof by contradiction.
-/
