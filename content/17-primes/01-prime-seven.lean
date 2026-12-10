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

`Nat.Prime p` says that `p` is prime: `p ≥ 2`, and the only divisors of `p` are `1` and `p`.
Lean's definition is phrased abstractly, so we work with it through characterisations such as

`Nat.prime_def_lt : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1`.

Two tools for checking finitely many cases: if the hypotheses bound `m`, say `hm : m < 3`,
then `interval_cases m` splits the goal into one case for each possible value (`m = 0, 1, 2`).
And `norm_num` can decide whether one specific number divides another.
-/

/-- $7$ is prime. -/
theorem primes_prime_seven : Nat.Prime 7 := by
  hint "`Nat.Prime` is abstract. Replace it with a characterisation you can check."
  hint (hidden := true) "Try `rw [Nat.prime_def_lt]`."
  rw [Nat.prime_def_lt]
  hint "The goal is a conjunction."
  hint (hidden := true) "Split it with `constructor`. The first half, `2 ≤ 7`, is a numerical
    fact for `norm_num`."
  constructor
  · norm_num
  · hint "Introduce `m` and the bound `m < 7`, but leave `m ∣ 7 → m = 1` as the goal."
    hint (hidden := true) "`intro m hm`."
    intro m hm
    hint "Only finitely many values of `m` are possible. Check them all."
    hint (hidden := true) "`interval_cases m` gives seven cases, such as `2 ∣ 7 → 2 = 1`, each a
      statement about specific numbers that `norm_num` can settle. `t₁ <;> t₂` runs `t₂` on
      every goal `t₁` produces."
    hint (hidden := true) "Try `interval_cases m <;> norm_num`."
    interval_cases m <;> norm_num

/-!
# Conclusion

`t₁ <;> t₂` runs `t₂` on every goal produced by `t₁`. Here: for `m = 1` the goal `1 = 1` is
trivial, and in every other case the hypothesis (`0 ∣ 7`, `2 ∣ 7`, …) is false, so the
implication holds.

Another characterisation is `Nat.prime_def : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p`.
-/
