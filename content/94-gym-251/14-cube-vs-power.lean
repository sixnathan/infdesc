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
id: gym-251.cube-vs-power
title: Cubes against powers of two
difficulty: 2
tags: induction asymptotics
needs: induction
goal_form: intro hn
---
-/

/-- For every $n \ge 10$, $n^3 \le 2^n$. -/
theorem gym_251_cube_vs_power (n : ℕ) :
    10 ≤ n → n ^ 3 ≤ 2 ^ n := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Induct from $10$ ($1000 ≤ 1024$). The step needs $(k+1)^3 ≤ 2k^3$, i.e. $3k^2 + 3k + 1 ≤ k^3$, true since $k ≥ 10$."
  hint (hidden := true) "Prove `3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3` with `nlinarith`, rewrite `2 ^ (k + 1)` with `pow_succ 2 k`, then `nlinarith`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with`."
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
    rw [pow_succ 2 k]
    nlinarith

/-!
# On paper
Induct on $n \ge 10$. For $n = 10$: $1000 \le 1024$. Suppose $k \ge 10$ and $k^3 \le 2^k$. Since $k \ge 10$, $k^3 \ge 10k^2 = 3k^2 + 7k^2 \ge 3k^2 + 70k > 3k^2 + 3k + 1$. Hence $(k+1)^3 = k^3 + 3k^2 + 3k + 1 \le 2k^3 \le 2 \cdot 2^k = 2^{k+1}$.
-/
