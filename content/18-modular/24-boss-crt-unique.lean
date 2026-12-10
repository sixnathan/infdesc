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
id: modular.boss-crt-unique
title: "Boss: uniqueness in the CRT"
disabled_tactics: simp
---

# Intro

Last step of the Chinese remainder theorem: the solution is unique modulo `m * n`. If two
numbers `x` and `y` agree modulo `m` and modulo `n`, with `m`, `n` coprime, then they agree
modulo `m * n`.
-/

/-- If $um + vn = 1$, $x \equiv y \pmod m$ and $x \equiv y \pmod n$, then
$x \equiv y \pmod{mn}$. -/
theorem modular_boss_crt_unique (m n u v x y : ℤ) (h : u * m + v * n = 1)
    (hm : x ≡ y [ZMOD m]) (hn : x ≡ y [ZMOD n]) : x ≡ y [ZMOD m * n] := by
  hint "Strategy: multiply `y - x` by Bézout's `1 = u * m + v * n`, the trick you used in the
  Division world to cancel coprime factors. First, convert everything to divisibility and unpack
  the hypotheses."
  hint (hidden := true) "`rw [Int.modEq_iff_dvd] at *`, `obtain ⟨k, hk⟩ := hm`,
  `obtain ⟨l, hl⟩ := hn`."
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨k, hk⟩ := hm
  obtain ⟨l, hl⟩ := hn
  hint "Now `hk : y - x = m * k` and `hl : y - x = n * l`. Expand `(y - x) * (u * m + v * n)`,
  using `hl` in the `m` term and `hk` in the `n` term."
  hint (hidden := true) "`y - x = u * m * (n * l) + v * n * (m * k) = m * n * (u * l + v * k)`."
  hint (hidden := true) "Try `use u * l + v * k`."
  use u * l + v * k
  hint "Now a `calc`: start with `y - x = (y - x) * (u * m + v * n) := by rw [h, mul_one]`."
  hint (hidden := true) "```
calc y - x = (y - x) * (u * m + v * n) := by rw [h, mul_one]
  _ = u * m * (y - x) + v * n * (y - x) := by ring
  _ = u * m * (n * l) + v * n * (m * k) := by rw [← hk, ← hl]
  _ = m * n * (u * l + v * k) := by ring
```"
  calc y - x = (y - x) * (u * m + v * n) := by rw [h, mul_one]
    _ = u * m * (y - x) + v * n * (y - x) := by ring
    _ = u * m * (n * l) + v * n * (m * k) := by rw [← hk, ← hl]
    _ = m * n * (u * l + v * k) := by ring

/-!
# Conclusion

Together with the previous level: a system of congruences modulo coprime `m` and `n` has
exactly one solution modulo `m * n`. In the language of `ZMod`: `ZMod (m * n)` behaves like
pairs from `ZMod m × ZMod n`.

That completes the number theory chapter: divisibility, primes and modular arithmetic.
-/
