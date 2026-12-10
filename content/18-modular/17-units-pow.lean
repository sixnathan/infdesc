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

The rest of the book's proof of Euler's theorem: if `u` is a unit modulo `n`, then
`u ^ φ(n) = 1`. New tools:

* `Finset.prod_mul_distrib : ∏ x ∈ s, f x * g x = (∏ x ∈ s, f x) * ∏ x ∈ s, g x`;
* `Finset.prod_const b : ∏ _x ∈ s, b = b ^ s.card`;
* `ZMod.card_units_eq_totient n : Fintype.card (ZMod n)ˣ = φ n`: there are `φ(n)` units;
* `mul_eq_right : a * b = b ↔ a = 1` (cancelling `b`).

`Fintype.card (ZMod n)ˣ` is by definition `Finset.univ.card`, the number of units.
-/

open scoped Nat

/-- If $u$ is a unit modulo $n$, then $u^{\varphi(n)} = 1$. -/
theorem units_pow_totient (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : u ^ Nat.totient n = 1 := by
  hint "Strategy: in `∏ x, u * x = ∏ x, x` (the previous level), pull out the `φ(n)` factors `u`
  and cancel the product of all units."
  hint (hidden := true) "Try `have h := prod_units_mul_left n u`."
  have h := prod_units_mul_left n u
  hint "Pull the `u`s out of the product on the left of `h`."
  hint (hidden := true) "`Finset.prod_mul_distrib` splits the product, and `Finset.prod_const` turns
  `∏ x, u` into a power."
  hint (hidden := true) "Try `rw [Finset.prod_mul_distrib, Finset.prod_const] at h`."
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h
  hint "Now `h : u ^ Finset.univ.card * ∏ x, x = ∏ x, x`. Make the goal's exponent match."
  hint (hidden := true) "`φ n` is the number of units: `rw [← ZMod.card_units_eq_totient]`."
  rw [← ZMod.card_units_eq_totient]
  hint "Cancel the product in `h`: `mul_eq_right`."
  hint (hidden := true) "`exact mul_eq_right.mp h`."
  exact mul_eq_right.mp h

/-!
# Conclusion

Now in your inventory as `units_pow_totient`. Only the size of the group of units mattered:
this is a first glimpse of Lagrange's theorem from group theory.
-/
