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
id: modular.crt-exists
title: The Chinese remainder theorem
disabled_tactics: simp
---

# Intro

**Chinese remainder theorem.** If `m` and `n` are coprime, then for any `a` and `b` the
system

`x ≡ a (mod m)`, `x ≡ b (mod n)`

has a solution, unique modulo `m * n`.

Existence comes straight from Bézout. Write `u * m + v * n = 1`. Then `v * n ≡ 1 (mod m)`
and `v * n ≡ 0 (mod n)`, while `u * m` does the opposite. So

`x = a * v * n + b * u * m`

does the job.
-/

/-- If $um + vn = 1$, then $x = avn + bum$ satisfies $x \equiv a \pmod m$ and
$x \equiv b \pmod n$. -/
theorem modular_crt_exists (m n a b u v : ℤ) (h : u * m + v * n = 1) :
    a * v * n + b * u * m ≡ a [ZMOD m] ∧ a * v * n + b * u * m ≡ b [ZMOD n] := by
  hint "Two congruences: `constructor`, and in each, `rw [Int.modEq_iff_dvd]`."
  constructor
  · rw [Int.modEq_iff_dvd]
    hint "You need `m ∣ a - (a * v * n + b * u * m)`. Using `v * n = 1 - u * m`, the
    difference is `m * (a * u - b * u)`."
    hint (hidden := true) "`use a * u - b * u`, then
    `have e : v * n = 1 - u * m := by linarith`, and a `calc` that replaces `a * v * n` by
    `a * (v * n)` and rewrites with `e`."
    use a * u - b * u
    have e : v * n = 1 - u * m := by linarith
    calc a - (a * v * n + b * u * m) = a - (a * (v * n) + b * u * m) := by ring
      _ = a - (a * (1 - u * m) + b * u * m) := by rw [e]
      _ = m * (a * u - b * u) := by ring
  · rw [Int.modEq_iff_dvd]
    hint "Symmetric: now `u * m = 1 - v * n`, and the multiplier is `b * v - a * v`."
    use b * v - a * v
    have e : u * m = 1 - v * n := by linarith
    calc b - (a * v * n + b * u * m) = b - (a * v * n + b * (u * m)) := by ring
      _ = b - (a * v * n + b * (1 - v * n)) := by rw [e]
      _ = n * (b * v - a * v) := by ring

/-!
# Conclusion

For example, with `m = 3`, `n = 5`: `2 * 3 + (-1) * 5 = 1`, so the solution of `x ≡ 2 (mod 3)`,
`x ≡ 3 (mod 5)` is `x = 2 * (-1) * 5 + 3 * 2 * 3 = 8`. Check: `8 = 2 * 3 + 2 = 5 + 3`.
-/
