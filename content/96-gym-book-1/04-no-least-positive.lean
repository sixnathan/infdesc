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
id: gym-book-1.no-least-positive
title: "No least positive real"
difficulty: 1
tags: logic contradiction reals
needs: numbers
---
-/

/-- There is no positive real number $a$ with $a \le b$ for every positive real $b$. (Book, Exercise 1.1.39) -/
theorem book1_no_least_positive : ¬ ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → a ≤ b := by
  hint (hidden := true) "Suppose $a$ were such a number and look at $\\frac a2$."
  hint (hidden := true) "Try `rintro ⟨a, ha, h⟩`."
  rintro ⟨a, ha, h⟩
  have := h (a / 2) (by linarith)
  linarith

/-!
# On paper
Suppose for contradiction that $a > 0$ and $a \le b$ for all reals $b > 0$. Then $\frac a2 > 0$, so $a \le \frac a2$ by assumption. Subtracting $\frac a2$ gives $\frac a2 \le 0$, so $a \le 0$, contradicting $a > 0$. Hence no such $a$ exists.
-/
