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
id: gym-induction.bernoulli
title: Bernoulli's inequality
difficulty: 2
tags: induction inequalities reals
needs: finite-sets
goal_form: intro hx n
---
-/

/-- For every real $x \ge -1$ and every $n$, $1 + nx \le (1+x)^n$. -/
theorem gym_induction_bernoulli (x : ℝ) :
    -1 ≤ x → ∀ n : ℕ, 1 + n * x ≤ (1 + x) ^ n := by
  hint (hidden := true) "Try `intro hx n`."
  intro hx n
  hint (hidden := true) "Induct on $n$. Multiply the hypothesis by $1 + x \\ge 0$; the extra term $kx^2$ is nonnegative."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) := by
      apply mul_le_mul_of_nonneg_right ih
      linarith
    have h2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-!
# On paper
By induction on $n$. For $n = 0$ both sides are $1$. Suppose $1 + kx \le (1+x)^k$. Since $1 + x \ge 0$, multiplying by it keeps the inequality:
$$(1+x)^{k+1} \ge (1 + kx)(1 + x) = 1 + (k+1)x + kx^2 \ge 1 + (k+1)x,$$
as $kx^2 \ge 0$. The hypothesis $x \ge -1$ is exactly what makes the multiplication safe.
-/
