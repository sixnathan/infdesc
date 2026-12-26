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
id: gym-251.barber
title: The barber
difficulty: 1
tags: logic diagonalization
needs: quantifiers
---
-/

/-- For any relation $R$ on a set $A$, there is no $b \in A$ such that for all $x \in A$, $R(b, x)$ holds exactly when $R(x, x)$ fails. -/
theorem gym_251_barber {α : Type} (R : α → α → Prop) : ¬ ∃ b, ∀ x, R b x ↔ ¬ R x x := by
  hint (hidden := true) "Suppose there is such a `b`. What does its property say about `b` itself?"
  hint (hidden := true) "Try `rintro ⟨b, hb⟩`, then `have h := hb b`."
  rintro ⟨b, hb⟩
  have h := hb b
  tauto

/-!
# On paper
Suppose $b$ has the property. Taking $x = b$ gives $R(b, b) \iff \neg R(b, b)$. If $R(b, b)$ holds, then the equivalence gives $\neg R(b, b)$, a contradiction; so $\neg R(b, b)$, and then the equivalence gives $R(b, b)$, again a contradiction. Hence no such $b$ exists. (Read $R(b, x)$ as "$b$ shaves $x$", or as "program $b$ accepts input $x$": this is the diagonal argument in its barest form.)
-/
