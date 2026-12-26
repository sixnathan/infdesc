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
id: gym-induction.square-vs-power
title: Powers of two beat squares
difficulty: 2
tags: induction inequalities
needs: induction
goal_form: intro hn
---
-/

/-- For every $n \ge 4$, $n^2 \le 2^n$. -/
theorem gym_induction_square_vs_power (n : ℕ) :
    4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Induct from $4$. The step needs $(k+1)^2 \\le 2k^2$, which holds once $k \\ge 3$."
  hint (hidden := true) "Use `Nat.le_induction`; after writing $2^{k+1} = 2^k \\cdot 2$, `nlinarith` can combine the facts."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => norm_num | succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-!
# On paper
By induction from $n = 4$, where $16 \le 16$. Suppose $k \ge 4$ and $k^2 \le 2^k$. Since $k \ge 4$, $k^2 \ge 4k \ge 2k + 1$, so
$$(k+1)^2 = k^2 + 2k + 1 \le 2k^2 \le 2 \cdot 2^k = 2^{k+1}.$$
The claim fails at $n = 3$ ($9 > 8$), so the base cannot be lower; it holds again at $n = 0, 1, 2$ by accident.
-/
