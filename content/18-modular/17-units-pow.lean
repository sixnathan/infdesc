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
id: modular.units-pow
title: A unit to the power φ(n)
new_theorems: Finset.prod_mul_distrib Finset.prod_const ZMod.card_units_eq_totient mul_eq_right
provides: true
disabled_tactics: simp norm_num
blocked_theorems: ZMod.pow_totient pow_card_eq_one pow_card_eq_one' Nat.ModEq.pow_totient
---

# Intro

**Strategy.** In `∏ x, u * x = ∏ x, x`, pull out the `φ(n)` factors `u` and cancel the product
of all units. This finishes the book's proof of Euler's theorem, inside `ZMod n`. New:

```
Finset.prod_mul_distrib : ∏ x ∈ s, f x * g x = (∏ x ∈ s, f x) * ∏ x ∈ s, g x
Finset.prod_const b : ∏ _x ∈ s, b = b ^ s.card
ZMod.card_units_eq_totient n : Fintype.card (ZMod n)ˣ = φ n
mul_eq_right : a * b = b ↔ a = 1
```

> `Fintype.card (ZMod n)ˣ` is by definition `Finset.univ.card`, the number of units.
-/

open scoped Nat

/-- If $u$ is a unit modulo $n$, then $u^{\varphi(n)} = 1$. -/
theorem units_pow_totient (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : u ^ Nat.totient n = 1 := by
  hint "Start from the previous level."
  hint (hidden := true) "Try `have h := prod_units_mul_left n u`."
  have h := prod_units_mul_left n u
  hint "Pull the `u`s out of the product on the left of `h`."
  hint (hidden := true) "Split the product, then turn `∏ x, u` into a power."
  hint (hidden := true) "Try `rw [Finset.prod_mul_distrib, Finset.prod_const] at h`."
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h
  hint "Make the goal's exponent match the one in `h`."
  hint (hidden := true) "Try `rw [← ZMod.card_units_eq_totient]`."
  rw [← ZMod.card_units_eq_totient]
  hint "Cancel the product in `h`."
  hint (hidden := true) "Try `exact mul_eq_right.mp h`."
  exact mul_eq_right.mp h

/-!
# Conclusion

Now in your inventory as `units_pow_totient`. Only the number of units mattered: a first
glimpse of Lagrange's theorem from group theory.

# On paper

Let $U$ be the set of units modulo $n$, so $|U| = \varphi(n)$, and let $P = \prod_{x \in U} x$.
By the previous level,
$$P = \prod_{x \in U} ux = u^{\varphi(n)} P,$$
pulling out one factor $u$ for each of the $\varphi(n)$ elements of $U$. Since $P$ is a product of
units, it is a unit, so we may cancel it to get $u^{\varphi(n)} = 1$.
-/
