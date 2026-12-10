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
id: induction.later-base
title: Starting later
new_theorems: Nat.le_induction
---

# Intro

Some statements only become true from some point on. For example $2n + 1 < 2^n$ fails for
$n = 0, 1, 2$, but holds for every $n \ge 3$.

Induction can start at any base $b$: prove the statement for $b$, and prove the step from $k$
to $k + 1$ for every $k \ge b$. In Lean, if `ha : 5 ≤ a`, write

    induction a, ha using Nat.le_induction with
    | base => ...            -- the statement for 5
    | succ k hk ih => ...    -- hk : 5 ≤ k, ih : the statement for k

`using Nat.le_induction` tells `induction` to use this variant of the induction principle.
-/

open Nat

/-- For every natural number $n \geq 3$, $2n + 1 < 2^n$. -/
theorem induction_later_base (n : ℕ) (hn : 3 ≤ n) : 2 * n + 1 < 2 ^ n := by
  hint "The statement only holds from `3` on. Where should the induction start?"
  hint (hidden := true) "Start the induction at `3`, using `Nat.le_induction` with `hn`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with`, then
    `| base => ...` and `| succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base =>
    hint "Base case: `7 < 8`."
    hint (hidden := true) "Try `norm_num`."
    norm_num
  | succ k hk ih =>
    hint "Write `2 ^ (k + 1)` in terms of `2 ^ k`, then combine your hypotheses."
    hint (hidden := true) "After `pow_succ`, the goal follows linearly from `ih` and `hk`."
    hint (hidden := true) "Try `rw [pow_succ]` and then `linarith`."
    rw [pow_succ]
    linarith

/-!
# Conclusion

With base $3$: the step from $k$ to $k+1$ needs $2(k+1) + 1 \le 2(2k + 1)$, which is where
$k \ge 1$ is used. A base case of $0$ would fail, since the statement is false there.
-/
