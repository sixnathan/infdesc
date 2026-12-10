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

A `calc` block can mix `=` and `≡` steps. For example, given
`h : (2 : ℤ) ^ 5 ≡ -1 [ZMOD 11]`:

```
calc (2 : ℤ) ^ 10 = (2 ^ 5) ^ 2 := by ring
  _ ≡ (-1) ^ 2 [ZMOD 11] := h.pow 2
  _ = 1 := by ring
```
-/

/-- $7^{100} \equiv 1 \pmod{10}$. -/
theorem modular_last_digit : (7 : ℤ) ^ 100 ≡ 1 [ZMOD 10] := by
  hint "Look for a small power of `7` that is congruent to `1` modulo `10`."
  hint (hidden := true) "`7 ^ 4 = 2401 ≡ 1`. Record it with
  `have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by`."
  hint (hidden := true) "`have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by rw [Int.modEq_iff_dvd]; use -240; ring`."
  have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by
    rw [Int.modEq_iff_dvd]
    use -240
    ring
  hint "`100 = 4 * 25`: write `7 ^ 100` as a power of `7 ^ 4`."
  hint (hidden := true) "A `calc` like the one in the introduction: `7 ^ 100 = (7 ^ 4) ^ 25`, then
  `h.pow 25`, then `1 ^ 25 = 1`."
  hint (hidden := true) "```
calc (7 : ℤ) ^ 100 = (7 ^ 4) ^ 25 := by ring
  _ ≡ 1 ^ 25 [ZMOD 10] := h.pow 25
  _ = 1 := by ring
```"
  calc (7 : ℤ) ^ 100 = (7 ^ 4) ^ 25 := by ring
    _ ≡ 1 ^ 25 [ZMOD 10] := h.pow 25
    _ = 1 := by ring

/-!
# Conclusion

Finding a small power congruent to `1` is the standard trick for huge powers. Fermat's little
theorem, later in this world, guarantees such a power exists modulo a prime.
-/
