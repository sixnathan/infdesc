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
id: division.euclid-step
title: The Euclidean step
new_theorems: Nat.dvd_add_right Nat.gcd_rec
disabled_tactics: simp norm_num
blocked_theorems: Nat.gcd_mul_left_add_left Nat.gcd_mul_right_add_left Nat.gcd_add_mul_left_left Nat.gcd_add_mul_right_left Nat.gcd_mul_left_add_right Nat.gcd_mul_right_add_right Nat.gcd_add_mul_left_right Nat.gcd_add_mul_right_right
---

# Intro

The **Euclidean algorithm** rests on one observation: if `a' = b * q + a`, then `a'` and `b`
have exactly the same common divisors as `a` and `b`. Hence `gcd(b * q + a, b) = gcd(a, b)`,
and we can keep replacing the bigger number by its remainder until a zero appears.

You'll need:

- `Nat.dvd_add_right (h : k ∣ m) : k ∣ m + n ↔ k ∣ n`: once `k` divides `m`, it divides
  `m + n` exactly when it divides `n`.

Use `(Nat.dvd_add_right h).mp` and `.mpr` to go each way.
-/

/-- $\gcd(bq + a, b) = \gcd(a, b)$. -/
theorem division_euclid_step (a b q : ℕ) : Nat.gcd (b * q + a) b = Nat.gcd a b := by
  hint "This is an equation between two gcds. You have seen how to prove those."
  hint (hidden := true) "Show each side divides the other, and that a number divides a gcd by
    showing it divides both arguments."
  hint (hidden := true) "Try `apply dvd_antisymm`, then `apply Nat.dvd_gcd` in each part."
  apply dvd_antisymm
  · apply Nat.dvd_gcd
    · hint "Let `d = Nat.gcd (b * q + a) b`. What do you know `d` divides?"
      hint (hidden := true) "You know `d ∣ b * q + a` and `d ∣ b`; the second gives `d ∣ b * q`,
        and then `Nat.dvd_add_right` strips off `b * q`."
      hint (hidden := true) "`have h : Nat.gcd (b * q + a) b ∣ b * q := (Nat.gcd_dvd_right _ _).mul_right q`,
      then `exact (Nat.dvd_add_right h).mp (Nat.gcd_dvd_left _ _)`."
      have h : Nat.gcd (b * q + a) b ∣ b * q := (Nat.gcd_dvd_right _ _).mul_right q
      exact (Nat.dvd_add_right h).mp (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · hint "Now go the other way. What do you know `Nat.gcd a b` divides?"
      hint (hidden := true) "`Nat.gcd a b` divides `b * q` and `a`, so it divides the sum."
      hint (hidden := true) "`exact dvd_add ((Nat.gcd_dvd_right a b).mul_right q) (Nat.gcd_dvd_left a b)`."
      exact dvd_add ((Nat.gcd_dvd_right a b).mul_right q) (Nat.gcd_dvd_left a b)
    · exact Nat.gcd_dvd_right a b

/-!
# Conclusion

With `q` the quotient, this says `gcd(a, b) = gcd(r, b)` where `r` is the remainder of `a`
on division by `b`. Lean's own definition of `Nat.gcd` is exactly this recursion:
`Nat.gcd_rec m n : Nat.gcd m n = Nat.gcd (n % m) m`.

For example `gcd(252, 198) = gcd(54, 198) = gcd(36, 54) = gcd(18, 36) = gcd(0, 18) = 18`.
-/
