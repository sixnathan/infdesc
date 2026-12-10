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
id: division.lcm
title: Least common multiples
new_definitions: Nat.lcm
new_theorems: Nat.dvd_lcm_left Nat.dvd_lcm_right Nat.lcm_dvd Nat.gcd_mul_lcm
disabled_tactics: simp norm_num
blocked_theorems: Nat.lcm_dvd_mul
---

# Intro

The **least common multiple** `Nat.lcm a b` is the gcd's mirror image:

- `Nat.dvd_lcm_left a b : a ∣ Nat.lcm a b` and `Nat.dvd_lcm_right a b : b ∣ Nat.lcm a b`;
- `Nat.lcm_dvd : a ∣ m → b ∣ m → Nat.lcm a b ∣ m`: it divides every common multiple.
-/

/-- $\operatorname{lcm}(a, b) \mid ab$. -/
theorem division_lcm (a b : ℕ) : Nat.lcm a b ∣ a * b := by
  hint "Is `a * b` a multiple of both `a` and `b`?"
  hint (hidden := true) "The lcm divides every common multiple: use `Nat.lcm_dvd`."
  hint (hidden := true) "Try `apply Nat.lcm_dvd`."
  apply Nat.lcm_dvd
  · hint "A library fact from earlier in this world says this."
    hint (hidden := true) "`exact dvd_mul_right a b`."
    exact dvd_mul_right a b
  · hint (hidden := true) "`exact dvd_mul_left b a`."
    exact dvd_mul_left b a

/-!
# Conclusion

In fact `Nat.gcd a b * Nat.lcm a b = a * b` (`Nat.gcd_mul_lcm`), so the lcm is `a * b`
exactly when `a` and `b` are coprime.
-/
