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
id: gym-drills.pow-3-beats-43-n-squared
title: 3^n is at least 43n^2 from 7 on
difficulty: 2
tags: induction inequalities
needs: induction
goal_form: intro hn
---
-/

/-- For every natural number $n \ge 7$, $43n^2 \le 3^n$. -/
theorem drill_pow_3_beats_43_n_squared (n : ℕ) :
    7 ≤ n → 43 * n ^ 2 ≤ 3 ^ n := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Induct from $7$. In the step, $3^{k+1} = 3 \\cdot 3^k \\ge 3 \\cdot 43k^2$, and $2k^2 \\ge 2k + 1$ because $k \\ge 3$."
  hint (hidden := true) "After `rw [pow_succ (3 : ℕ) k]`, `nlinarith` needs `ih`, `hk` and the product `Nat.mul_le_mul hk hk`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => norm_num | succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (3 : ℕ) k]
    nlinarith [ih, hk, Nat.mul_le_mul hk hk]

/-!
# On paper
Induction on $n \ge 7$. Base: $43 \cdot 7^2 = 2107 \le 2187 = 3^{7}$. Step: suppose $43k^2 \le 3^k$ with $k \ge 7$. Since $k \ge 3$, $2k^2 \ge 3k \ge 2k + 1$, so $(k+1)^2 = k^2 + 2k + 1 \le 3k^2$. Therefore $43(k+1)^2 \le 3 \cdot 43k^2 \le 3 \cdot 3^k = 3^{k+1}$. (The bound $7$ is sharp: $43 \cdot 6^2 = 1548 > 729 = 3^{6}$.)
-/
