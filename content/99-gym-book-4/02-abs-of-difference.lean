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
id: gym-book-4.abs-of-difference
title: "The reverse triangle inequality"
difficulty: 1
tags: inequalities absolute-value
needs: inequalities
---
-/

/-- For all reals $x, y$: $\big||x| - |y|\big| \le |x - y|$. (Book, Exercise 9.1.12) -/
theorem book4_abs_of_difference (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  hint (hidden := true) "Bound $|x| - |y|$ and $|y| - |x|$ separately by $|x - y|$; then $|t| \\le c$ means $-c \\le t \\le c$."
  hint (hidden := true) "`abs_sub_abs_le_abs_sub x y : |x| - |y| ≤ |x - y|`, `abs_sub_comm`, and `abs_le`."
  hint (hidden := true) "Try `have h1 := abs_sub_abs_le_abs_sub x y`."
  have h1 := abs_sub_abs_le_abs_sub x y
  have h2 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

/-!
# On paper
By the triangle inequality, $|x| = |(x - y) + y| \le |x - y| + |y|$, so $|x| - |y| \le |x - y|$. Swapping the roles of $x$ and $y$ gives $|y| - |x| \le |y - x| = |x - y|$, that is, $-(|x| - |y|) \le |x - y|$. A real number $t$ with $t \le c$ and $-t \le c$ satisfies $|t| \le c$, so $\big||x| - |y|\big| \le |x - y|$.
-/
