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
id: gym-drills.pow-2-beats-1-n-squared
title: 2^n is at least n^2 from 4 on
difficulty: 2
tags: induction inequalities
---
-/

/-- For every natural number $n \ge 4$, $n^2 \le 2^n$. -/
theorem drill_pow_2_beats_1_n_squared (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  hint (hidden := true) "Induct from $4$. In the step, $2^{k+1} = 2 \\cdot 2^k \\ge 2 \\cdot k^2$, and $k^2 \\ge 2k + 1$ because $k \\ge 3$."
  hint (hidden := true) "After `rw [pow_succ (2 : ℕ) k]`, `nlinarith` needs `ih`, `hk` and the product `Nat.mul_le_mul hk hk`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => norm_num | succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith [ih, hk, Nat.mul_le_mul hk hk]

/-!
# On paper
Induction on $n \ge 4$. Base: $4^2 = 16 \le 16 = 2^{4}$. Step: suppose $k^2 \le 2^k$ with $k \ge 4$. Since $k \ge 3$, $k^2 \ge 3k \ge 2k + 1$, so $(k+1)^2 = k^2 + 2k + 1 \le 2k^2$. Therefore $(k+1)^2 \le 2 \cdot k^2 \le 2 \cdot 2^k = 2^{k+1}$. (The bound $4$ is sharp: $3^2 = 9 > 8 = 2^{3}$.)
-/
