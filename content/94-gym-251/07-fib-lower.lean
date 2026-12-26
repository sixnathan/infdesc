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
id: gym-251.fib-lower
title: Fibonacci grows exponentially
difficulty: 2
tags: recurrences induction
needs: induction
---
-/

/-- The Fibonacci numbers. -/
def F : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => F n + F (n + 1)

/-- With $F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_n + F_{n+1}$: for every $n$, $2^n \le F_{2n+1}$. -/
theorem gym_251_fib_lower (n : ℕ) : 2 ^ n ≤ F (2 * n + 1) := by
  hint (hidden := true) "Induct on `n`. Unfold $F_{2k+3} = F_{2k+1} + F_{2k+2}$ and $F_{2k+2} = F_{2k} + F_{2k+1}$: then $F_{2k+3} ≥ 2F_{2k+1}$."
  hint (hidden := true) "State the two unfoldings with `have`; `rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, F]` does the first."
  hint (hidden := true) "Try `induction n with`, then `| zero => norm_num [F]`."
  induction n with
  | zero => norm_num [F]
  | succ k ih =>
    have h1 : F (2 * (k + 1) + 1) = F (2 * k + 1) + F (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, F]
    have h2 : F (2 * k + 2) = F (2 * k) + F (2 * k + 1) := by
      rw [F]
    rw [h1, h2, pow_succ]
    omega

/-!
# On paper
Induct on $n$. For $n = 0$: $1 \le F_1 = 1$. Suppose $2^k \le F_{2k+1}$. Then $F_{2k+3} = F_{2k+1} + F_{2k+2} = F_{2k+1} + F_{2k} + F_{2k+1} \ge 2F_{2k+1} \ge 2 \cdot 2^k = 2^{k+1}$, using $F_{2k} \ge 0$.
-/
