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
goal_form: intro h hbc
---

# Intro

If `a ∣ b * c` and `a` shares no factor with `b`, then `a ∣ c`. By Bézout, "shares no
factor" means `u * a + v * b = 1` for some integers `u`, `v`, which is the form used here.
-/

/-- If $ua + vb = 1$ and $a \mid bc$, then $a \mid c$. -/
theorem division_coprime_cancel (a b c u v : ℤ) :
    u * a + v * b = 1 → a ∣ b * c → a ∣ c := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hbc`."
  intro h hbc
  hint "What does `hbc` give you?"
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := hbc`."
  obtain ⟨k, hk⟩ := hbc
  hint "How can `h` write `c` in terms of `a` and `b * c`?"
  hint (hidden := true) "Multiply `c` by `1 = u * a + v * b`. Chain with `calc`."
  hint (hidden := true) "Try `use c * u + v * k`, then `calc c = c * (u * a + v * b) := by rw [h, mul_one]`."
  use c * u + v * k
  calc c = c * (u * a + v * b) := by rw [h, mul_one]
    _ = a * (c * u) + v * (b * c) := by ring
    _ = a * (c * u) + v * (a * k) := by rw [hk]
    _ = a * (c * u + v * k) := by ring

/-!
# Conclusion

Over ℕ this is `Nat.Coprime.dvd_of_dvd_mul_left`, the key step of Euclid's lemma about
primes.

# On paper

Since $a \mid bc$, write $bc = ak$ with $k$ an integer. Multiplying the equation $ua + vb = 1$ by
$c$,
$$c = c(ua + vb) = a(cu) + v(bc) = a(cu) + v(ak) = a(cu + vk).$$
Since $cu + vk$ is an integer, $a \mid c$.
-/
