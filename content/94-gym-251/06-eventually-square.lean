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
id: gym-251.eventually-square
title: Eventually larger
difficulty: 2
tags: induction asymptotics
needs: induction
---
-/

/-- There is $N$ such that $n^2 \le 2^n$ for all $n \ge N$. -/
theorem gym_251_eventually_square : ∃ N, ∀ n ≥ N, n ^ 2 ≤ 2 ^ n := by
  hint (hidden := true) "Pick `N = 4` ($3^2 > 2^3$ but $4^2 = 2^4$), then induct from `4`: the step needs $2k + 1 ≤ k^2$."
  hint (hidden := true) "After `intro n hn`, use `Nat.le_induction` on `hn`."
  hint (hidden := true) "Try `use 4`."
  use 4
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    rw [pow_succ 2 k]
    nlinarith

/-!
# On paper
Take $N = 4$ and induct on $n \ge 4$. For $n = 4$: $16 \le 16$. Suppose $k \ge 4$ and $k^2 \le 2^k$. Since $k \ge 3$, $k^2 \ge 3k \ge 2k + 1$, so $(k+1)^2 = k^2 + 2k + 1 \le 2k^2 \le 2 \cdot 2^k = 2^{k+1}$.
-/
