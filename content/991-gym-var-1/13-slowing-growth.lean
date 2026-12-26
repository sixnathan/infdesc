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
id: gym-var-1.slowing-growth
title: "Growing ever more slowly"
difficulty: 2
tags: induction inequalities
family: Strengthening the induction hypothesis
needs: induction inequalities
goal_form: intro h0 hs
---
-/

/-- Let $x_0 = 1$ and $x_{n+1} = x_n \left(1 + \frac{1}{2^{n+1}}\right)$ in $\mathbb{Q}$. Then $x_n < 3$ for every $n \in \mathbb{N}$. -/
theorem gym_var1_slowing_growth (x : ℕ → ℚ) :
    x 0 = 1 → (∀ n, x (n + 1) = x n * (1 + 1 / 2 ^ (n + 1))) → ∀ n, x n < 3 := by
  hint (hidden := true) "Try `intro h0 hs`."
  intro h0 hs
  hint (hidden := true) "What goes wrong if you assume $x_n < 3$ and try to conclude $x_{n+1} < 3$? What would you like to know about the distance from $x_n$ to $3$?"
  hint (hidden := true) "Prove more: a bound smaller than $3$ which creeps up to $3$ as $n$ grows. Compute $x_1, x_2, x_3$ and compare the gap with $1/2^n$."
  hint (hidden := true) "For $n \\geq 1$: $x_n \\leq 3(1 - 1/2^n)$. With $t = 1/2^{n+1}$, the step is $(1-t)(1 + t/2) \\leq 1 - t/2$."
  hint (hidden := true) "Try `have key : ∀ n, x (n + 1) ≤ 3 * (1 - 1 / 2 ^ (n + 1)) := by ...`."
  have key : ∀ n, x (n + 1) ≤ 3 * (1 - 1 / 2 ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [hs, h0]
      norm_num
    | succ k ih =>
      have hpos : (0 : ℚ) < 1 / 2 ^ (k + 1) := by positivity
      have hhalf : (1 : ℚ) / 2 ^ (k + 1 + 1) = 1 / 2 ^ (k + 1) / 2 := by
        rw [pow_succ]
        field_simp
      rw [hs, hhalf]
      nlinarith
  intro n
  cases n with
  | zero =>
    rw [h0]
    norm_num
  | succ k =>
    have h := key k
    have hpos : (0 : ℚ) < 1 / 2 ^ (k + 1) := by positivity
    linarith

/-!
# Conclusion
The claim $x_n < 3$ is true but does not imply its own next case. A *stronger* claim, $x_n \leq 3(1 - 2^{-n})$, is easier to prove, since the induction hypothesis is stronger too.

# On paper
*Claim:* $x_n \leq 3(1 - 2^{-n})$ for all $n \geq 1$. For $n = 1$: $x_1 = \frac32 = 3(1 - \frac12)$. Suppose it holds for some $n \geq 1$ and let $t = 2^{-n} > 0$. Then
$$x_{n+1} = x_n\left(1 + \tfrac t2\right) \leq 3(1-t)\left(1 + \tfrac t2\right) = 3\left(1 - \tfrac t2 - \tfrac{t^2}{2}\right) \leq 3\left(1 - \tfrac t2\right),$$
which is the claim for $n+1$, because $2^{-(n+1)} = t/2$.

So $x_n \leq 3(1 - 2^{-n}) < 3$ for $n \geq 1$, and $x_0 = 1 < 3$. (The hypothesis $x_n < 3$ alone would only give $x_{n+1} < 3 + 3 \cdot 2^{-(n+1)}$.)
-/
