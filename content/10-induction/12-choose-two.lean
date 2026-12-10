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
id: induction.choose-two
title: Choosing pairs
new_theorems: Nat.choose_one_right
disabled_tactics: simp
blocked_theorems: Nat.choose_two_right Nat.triangle_succ
---

# Intro

How many pairs can be chosen from $n + 2$ things? We prove
$2\binom{n+2}{2} = (n+2)(n+1)$, i.e. $\binom{m}{2} = \frac{m(m-1)}{2}$.

Last level's result is now available as `Nat.choose_one_right : n.choose 1 = n`.
-/

open Nat

/-- For every $n$: $2\binom{n+2}{2} = (n+2)(n+1)$. -/
theorem induction_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  hint "The statement is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`. The base case
    `2 * choose 2 2 = 2 * 1` can be computed by `rfl`."
  induction n with
  | zero => rfl
  | succ k ih =>
    hint "Can you make the left side of `ih` appear in the goal?"
    hint (hidden := true) "Apply Pascal's rule, distribute the `2 *`, and use `ih`."
    hint (hidden := true) "Try `rw [choose_succ_succ, mul_add, ih]`."
    rw [choose_succ_succ, mul_add, ih]
    hint "What's left is `(k + 2).choose 1`, then algebra."
    hint (hidden := true) "Use last level's result, `choose_one_right`."
    hint (hidden := true) "Try `rw [choose_one_right]` and then `ring`."
    rw [choose_one_right]
    ring

/-!
# Conclusion

A more direct argument: pick the first element ($m$ ways) and the second ($m - 1$ ways), and
divide by $2$ because each pair was counted twice. Counting arguments like this one return in
the Counting world.
-/
