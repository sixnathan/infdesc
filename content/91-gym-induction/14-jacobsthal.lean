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
id: gym-induction.jacobsthal
title: A two-step recurrence
difficulty: 2
tags: recurrences strong-induction
needs: strong-induction
---

# Intro

The sequence $a_0 = a_1 = 1$, $a_{n+2} = a_{n+1} + 2a_n$ is `jac` in Lean, with integer values.
-/

/-- `jac 0 = 1`, `jac 1 = 1`, `jac (n + 2) = jac (n + 1) + 2 * jac n`. -/
def jac : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => jac (n + 1) + 2 * jac n

/-- Let $a_0 = a_1 = 1$ and $a_{n+2} = a_{n+1} + 2a_n$. For every $n$, $3a_n = 2^{n+1} + (-1)^n$. -/
theorem gym_induction_jacobsthal (n : ℕ) : 3 * jac n = 2 ^ (n + 1) + (-1) ^ n := by
  hint (hidden := true) "The recurrence looks back two steps: use strong induction and split $n$ into $0$, $1$ and $m + 2$."
  hint (hidden := true) "For $m + 2$, write $3a_{m+2} = 3a_{m+1} + 2 \\cdot 3a_m$ and use the hypothesis twice."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with | _ n ih => ...`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · rfl
    · rfl
    · have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have h : 3 * jac (m + 2) = 3 * jac (m + 1) + 2 * (3 * jac m) := by
        show 3 * (jac (m + 1) + 2 * jac m) = _
        ring
      rw [h, h1, h2]
      ring

/-!
# On paper
By strong induction. For $n = 0$: $3 = 2 + 1$; for $n = 1$: $3 = 4 - 1$. For $n = m + 2$, using the claim for $m$ and $m+1$:
$$3a_{m+2} = 3a_{m+1} + 2\cdot 3a_m = 2^{m+2} + (-1)^{m+1} + 2^{m+2} + 2(-1)^m = 2^{m+3} + (-1)^m,$$
and $(-1)^m = (-1)^{m+2}$. The closed form comes from the roots $2$ and $-1$ of $x^2 = x + 2$.
-/
