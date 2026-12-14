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
id: gym-induction.powers-of-three
title: How many twos divide $3^{2^n} - 1$
difficulty: 3
tags: induction divisibility
---
-/

/-- For every $n$, $2^{n+3} \mid 3^{2^{n+1}} - 1$ (in $\mathbb{Z}$). -/
theorem gym_induction_powers_of_three (n : ℕ) : (2 : ℤ) ^ (n + 3) ∣ 3 ^ (2 ^ (n + 1)) - 1 := by
  hint (hidden := true) "Induct on $n$. Factor $x^2 - 1 = (x - 1)(x + 1)$ with $x = 3^{2^{k+1}}$: the first factor gives $2^{k+3}$, the second is even."
  hint (hidden := true) "Show the factorisation with `pow_succ` and `pow_mul`, and evenness with `Odd.pow` and `Odd.add_one`; combine with `mul_dvd_mul`."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    have factor : (3 : ℤ) ^ (2 ^ (k + 1 + 1)) - 1
        = (3 ^ (2 ^ (k + 1)) - 1) * (3 ^ (2 ^ (k + 1)) + 1) := by
      rw [pow_succ 2 (k + 1), pow_mul]
      ring
    have hodd : Odd ((3 : ℤ) ^ (2 ^ (k + 1))) := Odd.pow ⟨1, by norm_num⟩
    have heven : (2 : ℤ) ∣ 3 ^ (2 ^ (k + 1)) + 1 := (Odd.add_one hodd).two_dvd
    rw [factor, show k + 1 + 3 = (k + 3) + 1 by ring, pow_succ]
    exact mul_dvd_mul ih heven

/-!
# On paper
By induction on $n$. For $n = 0$: $2^3 = 8$ divides $3^2 - 1 = 8$. Suppose $2^{k+3} \mid x - 1$ where $x = 3^{2^{k+1}}$. Then $3^{2^{k+2}} = x^2$ and
$$x^2 - 1 = (x - 1)(x + 1).$$
The first factor is divisible by $2^{k+3}$, and $x + 1$ is even because $x$, a power of $3$, is odd. So the product is divisible by $2^{k+4}$. Each squaring adds at least one factor of two.
-/
