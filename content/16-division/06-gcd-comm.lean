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
id: division.gcd-comm
title: Greatest common divisors
new_definitions: Nat.gcd
new_theorems: Nat.gcd_dvd_left Nat.gcd_dvd_right Nat.dvd_gcd Nat.gcd_comm
disabled_theorems: Nat.gcd_comm
---

# Intro

The **greatest common divisor** `Nat.gcd a b` is the largest number dividing both `a` and `b`
(with `Nat.gcd 0 0 = 0`). The useful way to think about it is through three facts:

- `Nat.gcd_dvd_left a b : Nat.gcd a b ∣ a`,
- `Nat.gcd_dvd_right a b : Nat.gcd a b ∣ b`,
- `Nat.dvd_gcd : k ∣ a → k ∣ b → k ∣ Nat.gcd a b`: every common divisor divides the gcd.

So the gcd is the common divisor that every other common divisor divides. Recall also that on
ℕ two numbers that each divide the other are equal (`dvd_antisymm`).
-/

/-- $\gcd(a, b) = \gcd(b, a)$. -/
theorem division_gcd_comm (a b : ℕ) : Nat.gcd a b = Nat.gcd b a := by
  hint "The three gcd facts are about divisibility, not equality. How can you turn an equation
    between natural numbers into divisibility?"
  hint (hidden := true) "Show each side divides the other, using antisymmetry."
  hint (hidden := true) "Try `apply dvd_antisymm`. It leaves two divisibility goals."
  apply dvd_antisymm
  · hint "Which of the three facts has a conclusion of the form `k ∣ Nat.gcd b a`?"
    hint (hidden := true) "To show something divides `Nat.gcd b a`, show it divides `b` and `a`."
    hint (hidden := true) "`apply Nat.dvd_gcd`, then `exact Nat.gcd_dvd_right a b` and
    `exact Nat.gcd_dvd_left a b`."
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_right a b
    · exact Nat.gcd_dvd_left a b
  · hint (hidden := true) "The same again, with `a` and `b` swapped."
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_right b a
    · exact Nat.gcd_dvd_left b a

/-!
# Conclusion

"Show each divides the other" is the standard way to prove gcd identities. The library's
name for this one is `Nat.gcd_comm`.

There is also `Int.gcd` for integers; it returns a natural number, and behaves the same way.
-/
