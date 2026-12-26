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
title: "Uniqueness in the CRT"
disabled_tactics: simp
goal_form: intro h hm hn
---

# Intro

Last step of the Chinese remainder theorem: the solution is unique modulo `m * n`.

Multiply `y - x` by Bézout's `1 = u * m + v * n`, the trick from the Division
world for cancelling coprime factors.
-/

/-- If $um + vn = 1$, $x \equiv y \pmod m$ and $x \equiv y \pmod n$, then
$x \equiv y \pmod{mn}$. -/
theorem modular_uniqueness_in_crt (m n u v x y : ℤ) :
    u * m + v * n = 1 → x ≡ y [ZMOD m] → x ≡ y [ZMOD n] → x ≡ y [ZMOD m * n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hm hn`."
  intro h hm hn
  hint "Convert everything to divisibility and unpack the hypotheses."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd] at *`, `obtain ⟨k, hk⟩ := hm`, `obtain ⟨l, hl⟩ := hn`."
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨k, hk⟩ := hm
  obtain ⟨l, hl⟩ := hn
  hint "Expand `(y - x) * (u * m + v * n)`: `hl` in the `m` term, `hk` in the `n` term."
  hint (hidden := true) "It equals `m * n * (u * l + v * k)`."
  hint (hidden := true) "Try `use u * l + v * k`."
  use u * l + v * k
  hint "A `calc`, starting `y - x = (y - x) * (u * m + v * n) := by rw [h, mul_one]`."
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

With the previous level: modulo coprime `m` and `n`, the system has exactly one solution modulo
`m * n`. So `ZMod (m * n)` behaves like pairs in `ZMod m × ZMod n`.

# On paper

By hypothesis $y - x = mk$ and $y - x = nl$ for some integers $k, l$. Multiplying $y - x$ by
$1 = um + vn$,
$$y - x = um(y - x) + vn(y - x) = um \cdot nl + vn \cdot mk = mn(ul + vk).$$
So $mn \mid y - x$, that is, $x \equiv y$ (mod $mn$).
-/
