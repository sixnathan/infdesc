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
id: gym-drills.no-solution-822x-702y-19
title: 822x + 702y never equals 19
difficulty: 2
tags: diophantine gcd number-theory
disabled_tactics: omega
needs: division
---
-/

/-- There are no integers $x, y$ with $822x + 702y = 19$. -/
theorem drill_no_solution_822x_702y_19 (x y : ℤ) : 822 * x + 702 * y ≠ 19 := by
  hint (hidden := true) "Compute $\\gcd(822, 702)$: it divides the left side for all $x, y$. Does it divide 19?"
  hint (hidden := true) "After `intro h`, prove `(6 : ℤ) ∣ 822 * x + 702 * y` with the witness `137 * x + 117 * y`, rewrite with `h` and let `norm_num` see the contradiction."
  hint (hidden := true) "Try `intro h`."
  intro h
  have hg : (6 : ℤ) ∣ 822 * x + 702 * y := ⟨137 * x + 117 * y, by ring⟩
  rw [h] at hg
  norm_num at hg

/-!
# On paper
By Euclid's algorithm ($822 = 1 \cdot 702 + 120$, $702 = 5 \cdot 120 + 102$, $120 = 1 \cdot 102 + 18$, $102 = 5 \cdot 18 + 12$, $18 = 1 \cdot 12 + 6$, $12 = 2 \cdot 6 + 0$), $\gcd(822, 702) = 6$; indeed $822 = 6 \cdot 137$ and $702 = 6 \cdot 117$. So for all integers $x, y$, $822x + 702y = 6(137x + 117y)$ is a multiple of $6$. But $19 = 6 \cdot 3 + 1$ is not a multiple of $6$, so $822x + 702y \ne 19$.
-/
