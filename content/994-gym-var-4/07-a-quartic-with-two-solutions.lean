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
id: gym-var-4.a-quartic-with-two-solutions
title: "A quartic equation in two unknowns"
family: Squares are never negative
difficulty: 2
tags: inequalities squares
needs: numbers
---
-/

/-- The only real solutions of $x^4 + y^4 + 2 = 4xy$ are $(x, y) = (1, 1)$ and $(x, y) = (-1, -1)$. -/
theorem gym_var_4_a_quartic_with_two_solutions (x y : ℝ) :
    x ^ 4 + y ^ 4 + 2 = 4 * x * y ↔ (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1) := by
  hint (hidden := true) "One equation, two unknowns, yet finitely many solutions. What special form could $x^4 + y^4 + 2 - 4xy$ have?"
  hint (hidden := true) "Write it as a sum of two squares. The squares of $x^2 - y^2$ and $xy - 1$ are good candidates."
  hint (hidden := true) "$x^4 + y^4 + 2 - 4xy = (x^2 - y^2)^2 + 2(xy - 1)^2$. Both squares must be $0$, so $x^2 = y^2$ and $xy = 1$."
  hint (hidden := true) "Try `constructor`, then `intro h` and `have h1 : (x ^ 2 - y ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y - 1)]`."
  constructor
  · intro h
    have key : (x ^ 2 - y ^ 2) ^ 2 + 2 * (x * y - 1) ^ 2 = 0 := by linarith
    have p1 := sq_nonneg (x ^ 2 - y ^ 2)
    have p2 := sq_nonneg (x * y - 1)
    have h1 : x ^ 2 - y ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h2 : x * y - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h3 : (x - y) * (x + y) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · obtain rfl : x = y := by linarith
      have h5 : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left
        constructor <;> linarith
      · right
        constructor <;> linarith
    · obtain rfl : y = -x := by linarith
      nlinarith [sq_nonneg x]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-!
# Conclusion
One equation became two, because a sum of squares can only vanish if every square does. This is the idea in its plainest form: move everything to one side and look for squares.

# On paper
Since $(x^2-y^2)^2 + 2(xy-1)^2 = x^4 - 2x^2y^2 + y^4 + 2x^2y^2 - 4xy + 2$, we have the identity
$$x^4 + y^4 + 2 - 4xy = (x^2-y^2)^2 + 2(xy-1)^2.$$
Suppose $(x, y)$ is a solution. Then the right side is $0$. Both terms are $\ge 0$, so both are $0$: $x^2 = y^2$ and $xy = 1$. From $(x-y)(x+y) = 0$ we get $y = x$ or $y = -x$.

- If $y = x$, then $x^2 = xy = 1$, so $x = 1$ or $x = -1$, giving $(1,1)$ and $(-1,-1)$.
- If $y = -x$, then $-x^2 = xy = 1$, which is impossible as $x^2 \ge 0$.

Conversely, $1 + 1 + 2 = 4 \cdot 1 \cdot 1$ and $1 + 1 + 2 = 4 \cdot (-1)(-1)$, so both pairs are solutions.
-/
