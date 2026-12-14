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
id: induction.lt-two-pow
title: An inequality
blocked_theorems: Nat.lt_two_pow_self
---

# Intro

Induction proves inequalities as well as equations.
-/

open Nat

/-- For every natural number $n$, $n < 2^n$. -/
theorem induction_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  hint "The claim is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "`0 < 2 ^ 0` is a calculation."
    hint (hidden := true) "Try `norm_num`."
    norm_num
  | succ k ih =>
    hint "Write `2 ^ (k + 1)` in terms of `2 ^ k`."
    hint (hidden := true) "Try `rw [pow_succ]`."
    rw [pow_succ]
    hint "How does the goal follow from `ih`?"
    hint (hidden := true) "`k + 1 < 2 ^ k + 1 ≤ 2 ^ k * 2`, linear in `2 ^ k`."
    hint (hidden := true) "Try `linarith`."
    linarith

/-!
# Conclusion

`linarith` never needed $2^k \ge 1$ separately: `k < 2 ^ k` already implies it. Inequality steps often need a little slack like this.

# On paper
By induction on $n$. For $n = 0$, $0 < 1 = 2^0$. Suppose $k < 2^k$. Then $1 \le 2^k$ (as $0 \le k < 2^k$), so
$$k + 1 < 2^k + 1 \le 2^k + 2^k = 2^{k+1}.$$
By induction, $n < 2^n$ for every $n$.
-/
