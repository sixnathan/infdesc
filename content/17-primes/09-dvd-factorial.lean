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
id: primes.dvd-factorial
title: Factorials have many divisors
new_theorems: Nat.factorial_pos Nat.dvd_factorial
disabled_theorems: Nat.dvd_factorial
goal_form: intro hm h
---

# Intro

Euclid's proof uses `n! + 1`. First, every `m` with `1 ≤ m ≤ n` divides
`n! = 1 * 2 * ⋯ * n`. In Lean `n !` is `Nat.factorial n`, defined step by step:

```
Nat.factorial_succ n : (n + 1)! = (n + 1) * n !
```

> The notation `n !` needs `open scoped Nat`, already done here.
-/

open scoped Nat

/-- If $0 < m \le n$ then $m \mid n!$. -/
theorem primes_dvd_factorial (m n : ℕ) :
    0 < m → m ≤ n → m ∣ n ! := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hm h`."
  intro hm h
  hint "`n !` is built step by step. Which proof method fits?"
  hint (hidden := true) "Induct on `n`."
  hint (hidden := true) "Try `induction n with | zero => … | succ n ih => …`."
  induction n with
  | zero =>
    hint "Look at `hm` and `h` together."
    hint (hidden := true) "`m ≤ 0` and `0 < m` clash. Try `omega`."
    omega
  | succ n ih =>
    hint "Which `m ≤ n + 1` does `ih` handle, and which not?"
    hint (hidden := true) "Unfold one factorial step, then split on `m = n + 1`."
    hint (hidden := true) "Try `rw [Nat.factorial_succ]`, then `by_cases hmn : m = n + 1`."
    rw [Nat.factorial_succ]
    by_cases hmn : m = n + 1
    · hint (hidden := true) "Try `rw [hmn]`, then `exact dvd_mul_right (n + 1) n !`."
      rw [hmn]
      exact dvd_mul_right (n + 1) n !
    · hint "Now `m ≤ n`, so `ih` applies."
      hint (hidden := true) "`m ∣ n !`, so `m` divides every multiple of it."
      hint (hidden := true) "Try `have hmn' : m ≤ n := by omega`, then `exact (ih hmn').mul_left (n + 1)`."
      have hmn' : m ≤ n := by omega
      exact (ih hmn').mul_left (n + 1)

/-!
# On paper

We use induction on $n$. If $n = 0$ there is no $m$ with $0 < m \le 0$, so there is nothing to
prove.

Suppose the claim holds for $n$, and let $0 < m \le n + 1$. Recall $(n + 1)! = (n + 1) \cdot n!$.
If $m = n + 1$, then $m$ is a factor of this product, so $m \mid (n + 1)!$. Otherwise $m \le n$,
so $m \mid n!$ by the induction hypothesis, and then $m$ divides the multiple $(n + 1) \cdot n!$.
-/
