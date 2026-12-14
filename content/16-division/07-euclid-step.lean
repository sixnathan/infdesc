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

The *Euclidean algorithm* rests on one fact. The pair `b * q + a`, `b` has the same common
divisors as `a`, `b`, so the gcds agree. Keep replacing the larger number by its remainder until a
zero appears. A new tool:

```
Nat.dvd_add_right (h : k ∣ m) : k ∣ m + n ↔ k ∣ n
```

Use `.mp` and `.mpr` to go each way.
-/

/-- $\gcd(bq + a, b) = \gcd(a, b)$. -/
theorem division_euclid_step (a b q : ℕ) : Nat.gcd (b * q + a) b = Nat.gcd a b := by
  hint "An equation between two gcds. You have proved one before."
  hint (hidden := true) "Antisymmetry, then `Nat.dvd_gcd` in each part."
  hint (hidden := true) "Try `apply dvd_antisymm`, then `apply Nat.dvd_gcd` in each part."
  apply dvd_antisymm
  · apply Nat.dvd_gcd
    · hint "Call this gcd `d`. What do you know `d` divides?"
      hint (hidden := true) "`d ∣ b` gives `d ∣ b * q`. Then strip off `b * q`."
      hint (hidden := true) "Try `have h : Nat.gcd (b * q + a) b ∣ b * q := (Nat.gcd_dvd_right _ _).mul_right q`, then `exact (Nat.dvd_add_right h).mp (Nat.gcd_dvd_left _ _)`."
      have h : Nat.gcd (b * q + a) b ∣ b * q := (Nat.gcd_dvd_right _ _).mul_right q
      exact (Nat.dvd_add_right h).mp (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · hint "Now the other way. What does `Nat.gcd a b` divide?"
      hint (hidden := true) "It divides `b * q` and `a`, so their sum."
      hint (hidden := true) "Try `exact dvd_add ((Nat.gcd_dvd_right a b).mul_right q) (Nat.gcd_dvd_left a b)`."
      exact dvd_add ((Nat.gcd_dvd_right a b).mul_right q) (Nat.gcd_dvd_left a b)
    · exact Nat.gcd_dvd_right a b

/-!
# Conclusion

Lean defines `Nat.gcd` by exactly this step (`Nat.gcd_rec`). For example
`gcd(252, 198) = gcd(54, 198) = gcd(36, 54) = gcd(18, 36) = gcd(0, 18) = 18`.

# On paper

Let $d = \gcd(bq + a, b)$ and $e = \gcd(a, b)$; we show each divides the other.

Since $d \mid b$, also $d \mid bq$. As $d \mid bq + a$, it divides the difference
$(bq + a) - bq = a$. So $d$ is a common divisor of $a$ and $b$, and $d \mid e$.

Conversely $e$ divides $a$ and $b$, hence divides the combination $bq + a$. So $e$ is a common
divisor of $bq + a$ and $b$, and $e \mid d$. Since $d, e \ge 0$ divide each other, $d = e$.
-/
