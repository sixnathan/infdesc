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
id: gym-counting.choose-le-pow
title: One entry of a row
difficulty: 2
tags: binomial induction
needs: induction
---
-/

/-- For all $n, k$: $\binom{n}{k} \le 2^n$. -/
theorem gym_choose_le_pow (n : ℕ) : ∀ k : ℕ, n.choose k ≤ 2 ^ n := by
  hint (hidden := true) "Induction on $n$, for every $k$ at once. In the step, Pascal's rule writes $\\binom{n+1}{k+1}$ as a sum of two entries of row $n$, each at most $2^n$."
  hint (hidden := true) "Split $k$ with `cases k`: `Nat.choose_zero_right` handles $k = 0$, and `Nat.choose_succ_succ` with `pow_succ` the rest."
  hint (hidden := true) "Try `induction n with | zero => ... | succ m ih => ...`."
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      rw [Nat.choose_zero_right]
      norm_num
    | succ j =>
      rw [show (0 : ℕ).choose (j + 1) = 0 from rfl]
      norm_num
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      rw [Nat.choose_zero_right]
      have : 0 < 2 ^ (m + 1) := by positivity
      omega
    | succ j =>
      rw [Nat.choose_succ_succ, pow_succ]
      have h1 := ih j
      have h2 := ih (j + 1)
      linarith

/-!
# On paper
By induction on $n$, for all $k$ at once. For $n = 0$, $\binom{0}{0} = 1 = 2^0$ and $\binom{0}{k} = 0$ for
$k \ge 1$. Suppose $\binom{m}{k} \le 2^m$ for every $k$. Then $\binom{m+1}{0} = 1 \le 2^{m+1}$, and
$$\binom{m+1}{j+1} = \binom{m}{j} + \binom{m}{j+1} \le 2^m + 2^m = 2^{m+1}.$$
(Counting gives a second proof: the $k$-element subsets of an $n$-element set are among its $2^n$ subsets.)
-/
