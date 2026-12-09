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
id: division.coprime-cancel
title: Cancelling a coprime factor
new_theorems: Nat.Coprime.dvd_of_dvd_mul_left
disabled_theorems: Nat.Coprime.dvd_of_dvd_mul_left
blocked_theorems: IsCoprime.dvd_of_dvd_mul_left IsCoprime.dvd_of_dvd_mul_right
---

# Intro

If `a` divides `b * c` and `a` shares no factor with `b`, then `a` must divide `c`. Bézout
makes this easy: coprimality gives `u * a + v * b = 1`, so

`c = c * (u * a + v * b) = a * (c * u) + v * (b * c)`,

and `a` divides both terms.

Write the chain of equalities with `calc`.
-/

/-- If $ua + vb = 1$ and $a \mid bc$, then $a \mid c$. -/
theorem division_coprime_cancel (a b c u v : ℤ) (h : u * a + v * b = 1) (hbc : a ∣ b * c) :
    a ∣ c := by
  hint "Unpack `hbc` to get `k` with `b * c = a * k`."
  obtain ⟨k, hk⟩ := hbc
  hint "Name the multiplier: from the informal proof, `c = a * (c * u + v * k)`."
  hint (hidden := true) "`use c * u + v * k`, then a `calc` starting
  `c = c * (u * a + v * b) := by rw [h, mul_one]`."
  use c * u + v * k
  calc c = c * (u * a + v * b) := by rw [h, mul_one]
    _ = a * (c * u) + v * (b * c) := by ring
    _ = a * (c * u) + v * (a * k) := by rw [hk]
    _ = a * (c * u + v * k) := by ring

/-!
# Conclusion

Over ℕ this is `Nat.Coprime.dvd_of_dvd_mul_left : Nat.Coprime k m → k ∣ m * n → k ∣ n`.
It is the key to Euclid's lemma about primes in the next world.
-/
