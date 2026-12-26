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
id: gym-book-4.fourth-powers
title: "Fourth powers and the pairwise products"
difficulty: 2
tags: inequalities
needs: numbers
---

# Intro

We prove the inequality; the book also asks when equality holds (exactly when $a = b = c$).
-/

/-- For all reals $a, b, c$: $a^4 + b^4 + c^4 \ge \dfrac{(ab + bc + ca)^2}{3}$. (Book, Exercise 9.E.9) -/
theorem book4_fourth_powers (a b c : ℝ) : a ^ 4 + b ^ 4 + c ^ 4 ≥ (a * b + b * c + c * a) ^ 2 / 3 := by
  hint (hidden := true) "Two steps: $(x + y + z)^2 \\le 3(x^2 + y^2 + z^2)$ with $x = ab$, $y = bc$, $z = ca$, and $a^2b^2 + b^2c^2 + c^2a^2 \\le a^4 + b^4 + c^4$. Both come from squares of differences."
  hint (hidden := true) "Clear the $3$ with `div_le_iff₀`, then give `nlinarith` the squares `sq_nonneg (a ^ 2 - b ^ 2)`, … and `sq_nonneg (a * b - b * c)`, …."
  hint (hidden := true) "Try `rw [ge_iff_le, div_le_iff₀ (by norm_num)]`."
  rw [ge_iff_le, div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2),
    sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]

/-!
# On paper
For any reals $x, y, z$ we have $(x + y + z)^2 \le 3(x^2 + y^2 + z^2)$, since the difference is $(x-y)^2 + (y-z)^2 + (z-x)^2 \ge 0$. With $x = ab$, $y = bc$, $z = ca$ this gives $(ab + bc + ca)^2 \le 3(a^2b^2 + b^2c^2 + c^2a^2)$. Applying the same fact $xy + yz + zx \le x^2 + y^2 + z^2$ to $x = a^2$, $y = b^2$, $z = c^2$ gives $a^2b^2 + b^2c^2 + c^2a^2 \le a^4 + b^4 + c^4$. Combining and dividing by $3$ proves the claim.
-/
