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
id: gym-induction.factorial-vs-power
title: Factorials beat powers of two
difficulty: 2
tags: induction inequalities
needs: induction
goal_form: intro hn
---
-/

/-- For every $n \ge 4$, $2^n \le n!$. -/
theorem gym_induction_factorial_vs_power (n : ℕ) :
    4 ≤ n → 2 ^ n ≤ n.factorial := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Induct from $4$: $(k+1)! = (k+1) \\cdot k!$, and $k + 1 \\ge 2$."
  hint (hidden := true) "Use `Nat.le_induction`, then `Nat.factorial_succ` and `pow_succ`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => decide | succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

/-!
# On paper
By induction from $n = 4$: $16 \le 24$. Suppose $k \ge 4$ and $2^k \le k!$. Then
$$2^{k+1} = 2 \cdot 2^k \le 2 \cdot k! \le (k+1)\, k! = (k+1)!,$$
since $k + 1 \ge 2$. For $n = 1, 2, 3$ the inequality fails ($2 > 1$, $4 > 2$, $8 > 6$).
-/
