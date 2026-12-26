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
id: gym-book-4.cubes-beat-product
title: "Sum of cubes versus the product"
difficulty: 2
tags: inequalities
needs: numbers
goal_form: intro ha hb hc
---

# Intro

The book asks to prove $\ge$ and say when equality holds. It never does, so we prove the strict inequality.
-/

/-- For all positive reals $a, b, c$: $a^3 + b^3 + c^3 > abc$. (Book, Exercise 9.E.7) -/
theorem book4_cubes_beat_product (a b c : ℝ) :
    0 < a → 0 < b → 0 < c → a ^ 3 + b ^ 3 + c ^ 3 > a * b * c := by
  hint (hidden := true) "Try `intro ha hb hc`."
  intro ha hb hc
  hint (hidden := true) "In fact $a^3 + b^3 + c^3 \\ge 3abc$ (AM–GM), and $3abc > abc$. The AM–GM step is $a^3 + b^3 + c^3 - 3abc = \\frac12(a+b+c)\\big[(a-b)^2 + (b-c)^2 + (c-a)^2\\big]$."
  hint (hidden := true) "Give `nlinarith` the products `mul_nonneg hs (sq_nonneg (a - b))` (and the other two), where `hs : 0 ≤ a + b + c`, plus `0 < a * b * c`."
  hint (hidden := true) "Try `have habc : 0 < a * b * c := by positivity`."
  have habc : 0 < a * b * c := by positivity
  have hs : 0 ≤ a + b + c := by positivity
  nlinarith [mul_nonneg hs (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (b - c)),
    mul_nonneg hs (sq_nonneg (c - a))]

/-!
# On paper
One checks by expanding that
$$a^3 + b^3 + c^3 - 3abc = \tfrac12 (a + b + c)\big[(a - b)^2 + (b - c)^2 + (c - a)^2\big].$$
Since $a + b + c > 0$ and squares are non-negative, the right side is $\ge 0$, so $a^3 + b^3 + c^3 \ge 3abc$. As $abc > 0$, we have $3abc > abc$, hence $a^3 + b^3 + c^3 > abc$. In particular equality $a^3 + b^3 + c^3 = abc$ never occurs.
-/
