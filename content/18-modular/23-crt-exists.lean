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
goal_form: intro h
---

# Intro

**Chinese remainder theorem.** If `m` and `n` are coprime, the system `x ≡ a (mod m)`,
`x ≡ b (mod n)` has a solution, unique modulo `m * n`. This level is existence. Coprimality
enters as a Bézout combination `u * m + v * n = 1`, and the statement names the solution.
-/

/-- If $um + vn = 1$, then $x = avn + bum$ satisfies $x \equiv a \pmod m$ and
$x \equiv b \pmod n$. -/
theorem modular_crt_exists (m n a b u v : ℤ) :
    u * m + v * n = 1 → a * v * n + b * u * m ≡ a [ZMOD m] ∧ a * v * n + b * u * m ≡ b [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Two congruences to prove."
  hint (hidden := true) "Try `constructor`, and in each part `rw [Int.modEq_iff_dvd]`."
  constructor
  · rw [Int.modEq_iff_dvd]
    hint "Modulo `m`, `v * n` behaves like `1`: `v * n = 1 - u * m`."
    hint (hidden := true) "Substituting, the difference is `m * (a * u - b * u)`."
    hint (hidden := true) "Try `use a * u - b * u`, `have e : v * n = 1 - u * m := by linarith`, then a `calc` rewriting with `e`."
    use a * u - b * u
    have e : v * n = 1 - u * m := by linarith
    calc a - (a * v * n + b * u * m) = a - (a * (v * n) + b * u * m) := by ring
      _ = a - (a * (1 - u * m) + b * u * m) := by rw [e]
      _ = m * (a * u - b * u) := by ring
  · rw [Int.modEq_iff_dvd]
    hint "Symmetric to the first part: now `u * m = 1 - v * n`."
    hint (hidden := true) "The multiplier is `b * v - a * v`."
    hint (hidden := true) "Try `use b * v - a * v`, `have e : u * m = 1 - v * n := by linarith`, then a `calc` as before."
    use b * v - a * v
    have e : u * m = 1 - v * n := by linarith
    calc b - (a * v * n + b * u * m) = b - (a * v * n + b * (u * m)) := by ring
      _ = b - (a * v * n + b * (1 - v * n)) := by rw [e]
      _ = n * (b * v - a * v) := by ring

/-!
# Conclusion

With `m = 3`, `n = 5`, `u = 2`, `v = -1`: the solution of `x ≡ 2 (mod 3)`, `x ≡ 3 (mod 5)` is
`2 * (-1) * 5 + 3 * 2 * 3 = 8`.

# On paper

Let $x = avn + bum$. From $um + vn = 1$ we get $vn = 1 - um$, so
$$x = a(1 - um) + bum = a + m(bu - au),$$
and therefore $x \equiv a$ (mod $m$). Symmetrically $um = 1 - vn$ gives
$$x = avn + b(1 - vn) = b + n(av - bv),$$
so $x \equiv b$ (mod $n$).
-/
