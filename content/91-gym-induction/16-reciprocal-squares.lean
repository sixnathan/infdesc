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
id: gym-induction.reciprocal-squares
title: Strengthen the hypothesis
difficulty: 3
tags: induction inequalities reals
needs: counting inequalities
goal_form: intro hn
---
-/

/-- For every $n \ge 1$, $\sum_{i=1}^{n} \frac{1}{i^2} \le 2 - \frac{1}{n}$. (So the sum stays below $2$, though "$\le 2$" alone is not provable by induction.) -/
theorem gym_induction_reciprocal_squares (n : ℕ) :
    1 ≤ n → (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ)) := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Induct from $1$. The step reduces to $\\frac{1}{(k+1)^2} \\le \\frac1k - \\frac1{k+1} = \\frac{1}{k(k+1)}$."
  hint (hidden := true) "Prove that key inequality with `div_sub_div` and `one_div_le_one_div_of_le`, then `push_cast` and `linarith`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => norm_num | succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have key : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [show (1 : ℝ) * (k + 1) - k * 1 = 1 by ring]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith
    push_cast
    linarith

/-!
# On paper
By induction from $n = 1$, where $1 \le 2 - 1$. Suppose $k \ge 1$ and $\sum_{i=1}^{k} \frac1{i^2} \le 2 - \frac1k$. Since $k(k+1) \le (k+1)^2$,
$$\frac{1}{(k+1)^2} \le \frac{1}{k(k+1)} = \frac1k - \frac1{k+1}.$$
Adding this to the hypothesis gives $\sum_{i=1}^{k+1} \frac1{i^2} \le 2 - \frac1k + \frac1k - \frac1{k+1} = 2 - \frac1{k+1}$. The bare bound $2$ would leave no room for the new term; the stronger statement carries its own slack.
-/
