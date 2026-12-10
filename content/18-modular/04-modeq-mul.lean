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
id: modular.modeq-mul
title: Multiplying congruences
new_theorems: Int.ModEq.mul Int.ModEq.mul_left Int.ModEq.mul_right
disabled_theorems: Int.ModEq.mul Int.ModEq.mul_left Int.ModEq.mul_right
disabled_tactics: simp
---

# Intro

Congruences can be multiplied too: if `a ≡ b` and `c ≡ d` modulo `n`, then `a * c ≡ b * d`.
-/

/-- If $a \equiv b$ and $c \equiv d \pmod n$, then $ac \equiv bd \pmod n$. -/
theorem modular_modeq_mul (n a b c d : ℤ) (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
    a * c ≡ b * d [ZMOD n] := by
  hint "Start as for addition: divisibility form, then unpack the hypotheses."
  hint (hidden := true) "`rw [Int.modEq_iff_dvd] at *`, then `obtain ⟨k, hk⟩ := h1` and
  `obtain ⟨l, hl⟩ := h2`."
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  hint "Here `hk : b - a = n * k` and `hl : d - c = n * l`. Write `b * d - a * c` in terms of
  `d - c` and `b - a`."
  hint (hidden := true) "Add and subtract a middle term: `b * d - a * c = b * (d - c) + c * (b - a)`.
  So the multiplier is `b * l + c * k`."
  hint (hidden := true) "Try `use b * l + c * k`."
  use b * l + c * k
  hint "Now prove `b * d - a * c = n * (b * l + c * k)` in steps, with a `calc`."
  hint (hidden := true) "First rewrite the left side as `b * (d - c) + c * (b - a)` (by `ring`),
  then rewrite with `hk` and `hl`, then `ring` again."
  hint (hidden := true) "`calc b * d - a * c = b * (d - c) + c * (b - a) := by ring`
  `_ = b * (n * l) + c * (n * k) := by rw [hk, hl]`
  `_ = n * (b * l + c * k) := by ring`."
  calc b * d - a * c = b * (d - c) + c * (b - a) := by ring
    _ = b * (n * l) + c * (n * k) := by rw [hk, hl]
    _ = n * (b * l + c * k) := by ring

/-!
# Conclusion

Library: `Int.ModEq.mul h1 h2`, and with a fixed factor `h.mul_left c : c * a ≡ c * b` and
`h.mul_right c : a * c ≡ b * c`.

So `≡` respects `+` and `*`: you may replace any number by a congruent one inside a sum or
product. This is what makes modular arithmetic work.
-/
