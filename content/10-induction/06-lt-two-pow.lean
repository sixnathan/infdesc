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

Induction works for inequalities as well as equations. **Claim.** $n < 2^n$.

Step: if $k < 2^k$, then $k + 1 < 2^k + 1 \le 2^k + 2^k = 2^{k+1}$, since $2^k \ge 1$.

Rewrite with `pow_succ` first, then let `linarith` combine the inequalities.
-/

open Nat

/-- For every natural number $n$, $n < 2^n$. -/
theorem induction_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  hint "Induction on `n`."
  induction n with
  | zero =>
    hint (hidden := true) "`norm_num`"
    norm_num
  | succ k ih =>
    hint "Rewrite `2 ^ (k + 1)` with `pow_succ`."
    rw [pow_succ]
    hint "Now combine `ih` with linear arithmetic."
    hint (hidden := true) "`linarith`"
    linarith

/-!
# Conclusion

In this case `linarith` didn't even need $2^k \ge 1$: since `k ≥ 0`, the hypothesis
`k < 2 ^ k` already gives $2^k \ge 1$. Inequalities by induction often need a little slack like
this in the step.
-/
