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
id: gym-book-3.fix-or-swap
title: "An involution fixes or swaps"
difficulty: 1
tags: fixed-points
disabled_tactics: tauto
needs: numbers
goal_form: intro hh a
---
-/

/-- Let $h : X \to X$ be an involution and $a \in X$. Then $h$ fixes $a$, or swaps it with another element: $h(a) = b$ and $h(b) = a$ for some $b \neq a$. (Book, Exercise 8.2.9) -/
theorem book3_fix_or_swap {X : Type} (h : X → X) :
    (∀ x, h (h x) = x) → ∀ a : X, (h a = a ∨ ∃ b, b ≠ a ∧ h a = b ∧ h b = a) := by
  hint (hidden := true) "Try `intro hh a`."
  intro hh a
  hint (hidden := true) "Either $h(a) = a$, or take $b = h(a)$."
  hint (hidden := true) "`by_cases ha : h a = a`; in the second case the witness is `h a`, and `hh a` is the last part."
  hint (hidden := true) "Try `by_cases ha : h a = a`."
  by_cases ha : h a = a
  · left
    exact ha
  · right
    exact ⟨h a, ha, rfl, hh a⟩

/-!
# On paper
Either $h(a) = a$, in which case $h$ fixes $a$ and we are done, or $h(a) \neq a$. In the second case let $b = h(a)$; then
$b \neq a$ and $h(a) = b$ by definition, and $h(b) = h(h(a)) = a$ since $h$ is an involution. So $h$ swaps $a$ with the
different element $b$.
-/
