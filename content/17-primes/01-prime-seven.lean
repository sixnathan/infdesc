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
id: primes.prime-seven
title: Seven is prime
new_theorems: Nat.prime_def_lt Nat.prime_def
disabled_tactics: decide
blocked_theorems: Nat.prime_seven
---

# Intro

**Definition.** `Nat.Prime p` says `p ≥ 2` and the only divisors of `p` are `1` and `p`.
Lean's definition is abstract, so work through a characterisation:

```
Nat.prime_def_lt : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1
```

With a bound such as `hm : m < 3`, `interval_cases m` makes one goal per value of `m`.
`norm_num` settles divisibility between specific numbers.
-/

/-- $7$ is prime. -/
theorem primes_prime_seven : Nat.Prime 7 := by
  hint "Replace the abstract `Nat.Prime` by something you can check."
  hint (hidden := true) "Try `rw [Nat.prime_def_lt]`."
  rw [Nat.prime_def_lt]
  hint "The goal is a conjunction."
  hint (hidden := true) "Try `constructor`. Then `norm_num` proves `2 ≤ 7`."
  constructor
  · norm_num
  · hint "Introduce `m` and `m < 7`, leaving the implication as the goal."
    hint (hidden := true) "Try `intro m hm`."
    intro m hm
    hint "Only finitely many values of `m` are possible. Check them all."
    hint (hidden := true) "`t₁ <;> t₂` runs `t₂` on every goal `t₁` makes."
    hint (hidden := true) "Try `interval_cases m <;> norm_num`."
    interval_cases m <;> norm_num

/-!
# Conclusion

For `m = 1` the goal `1 = 1` is trivial. For every other `m` the hypothesis, such as
`2 ∣ 7`, is false, so the implication holds.

# On paper

Certainly $7 \ge 2$. Let $m < 7$ be a divisor of $7$; we show $m = 1$. We check each possibility.
$m = 0$ is impossible, since $0$ divides only $0$. For $m = 2, 3, 4, 5, 6$, dividing $7$ by $m$
leaves remainder $1, 1, 3, 2, 1$ respectively, which is not $0$, so $m \nmid 7$. The only case left
is $m = 1$. Hence the only divisor of $7$ below $7$ is $1$, and $7$ is prime.
-/
