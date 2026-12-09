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
id: modular.last-digit
title: The last digit of 7¹⁰⁰
disabled_tactics: decide norm_num simp omega rfl tauto
---

# Intro

What is the last digit of `7 ^ 100`? The number has 85 digits, but we only care about it
modulo `10`.

`7 ^ 4 = 2401 ≡ 1 (mod 10)`, so `7 ^ 100 = (7 ^ 4) ^ 25 ≡ 1 ^ 25 = 1`. The last digit is `1`.

A `calc` block can mix `=` and `≡` steps:

```
calc (7 : ℤ) ^ 100 = (7 ^ 4) ^ 25 := by ring
  _ ≡ 1 ^ 25 [ZMOD 10] := h.pow 25
  _ = 1 := by ring
```
-/

/-- $7^{100} \equiv 1 \pmod{10}$. -/
theorem modular_last_digit : (7 : ℤ) ^ 100 ≡ 1 [ZMOD 10] := by
  hint "First establish `7 ^ 4 ≡ 1 [ZMOD 10]`."
  hint (hidden := true) "`have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by rw [Int.modEq_iff_dvd]; use -240; ring`."
  have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by
    rw [Int.modEq_iff_dvd]
    use -240
    ring
  hint "Now the `calc` from the introduction."
  calc (7 : ℤ) ^ 100 = (7 ^ 4) ^ 25 := by ring
    _ ≡ 1 ^ 25 [ZMOD 10] := h.pow 25
    _ = 1 := by ring

/-!
# Conclusion

Finding a small power congruent to `1` is the standard trick for huge powers. Fermat's little
theorem, later in this world, guarantees such a power exists modulo a prime.
-/
