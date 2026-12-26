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
id: gym-var-4.the-best-constant
title: "The best constant"
family: Squares are never negative
difficulty: 3
tags: inequalities squares sharpness
blocked_theorems: sq_sum_le_card_mul_sum_sq Finset.sum_mul_sq_le_sq_mul_sq Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul sum_div_card_sq_le_sum_sq_div_card inner_mul_le_norm_mul_norm inner_le_nnorm_mul_nnorm
needs: counting
goal_form: intro hn C
---
-/

/-- Let $n \ge 1$ and let $C$ be a real number. The inequality $\left(\sum_{i<n} x_i\right)^2 \le C \sum_{i<n} x_i^2$ holds for all real numbers $x_0, \dots, x_{n-1}$ if and only if $C \ge n$. -/
theorem gym_var_4_the_best_constant (n : ℕ) :
    1 ≤ n → ∀ C : ℝ, ((∀ x : ℕ → ℝ, (∑ i ∈ Finset.range n, x i) ^ 2 ≤ C * ∑ i ∈ Finset.range n, x i ^ 2)
      ↔ (n : ℝ) ≤ C) := by
  hint (hidden := true) "Try `intro hn C`."
  intro hn C
  hint (hidden := true) "One direction asks for a good choice of $x$. For the other you must prove the inequality with $C = n$. When would it be an equality?"
  hint (hidden := true) "All $x_i$ equal gives $n^2 ≤ Cn$. Conversely, measure how far the $x_i$ are from being equal: with $S = ∑ x_i$, look at $∑ (n x_i - S)^2 ≥ 0$."
  hint (hidden := true) "$∑ (n x_i - S)^2 = n (n ∑ x_i^2 - S^2)$."
  hint (hidden := true) "Try `have hpos : (0 : ℝ) < n := by exact_mod_cast hn`, then `constructor`."
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    have h1 := h (fun _ => 1)
    simp at h1
    nlinarith
  · intro hC x
    have key : ∀ S : ℝ, ∑ i ∈ Finset.range n, (n * x i - S) ^ 2
        = n ^ 2 * ∑ i ∈ Finset.range n, x i ^ 2 - 2 * n * S * ∑ i ∈ Finset.range n, x i
          + n * S ^ 2 := by
      intro S
      have e : ∀ i ∈ Finset.range n, (n * x i - S) ^ 2
          = n ^ 2 * x i ^ 2 - 2 * n * S * x i + S ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := key (∑ i ∈ Finset.range n, x i)
    have h2 : 0 ≤ ∑ i ∈ Finset.range n, (n * x i - ∑ i ∈ Finset.range n, x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h3 : 0 ≤ (n : ℝ) * (n * ∑ i ∈ Finset.range n, x i ^ 2 - (∑ i ∈ Finset.range n, x i) ^ 2) := by
      linarith
    have h4 := nonneg_of_mul_nonneg_right h3 hpos
    have h5 : 0 ≤ ∑ i ∈ Finset.range n, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right hC h5
    linarith

/-!
# Conclusion
Cauchy–Schwarz with the vector $(1, \dots, 1)$, and now you know that nothing smaller than $n$ works. The squares tell you where equality holds (all $x_i$ equal), and that is exactly the test vector for sharpness.

# On paper
($\Rightarrow$) Apply the inequality to $x_0 = \dots = x_{n-1} = 1$: $n^2 \le C n$. As $n > 0$, $n \le C$.

($\Leftarrow$) Let $C \ge n$, and write $S = \sum x_i$, $Q = \sum x_i^2$. Then
$$0 \le \sum_{i<n} (n x_i - S)^2 = n^2 Q - 2nS \cdot S + n S^2 = n\,(nQ - S^2).$$
Dividing by $n > 0$ gives $S^2 \le nQ$. Since $Q \ge 0$ and $n \le C$, $nQ \le CQ$, so $S^2 \le CQ$, as required.

The square $\sum (nx_i - S)^2$ vanishes exactly when every $x_i$ is the mean $S/n$, which explains why the all-ones vector shows that $n$ cannot be improved.
-/
