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
id: modular.modeq-add
title: Adding congruences
new_theorems: Int.ModEq.add Int.ModEq.add_right Int.ModEq.add_left
disabled_theorems: Int.ModEq.add Int.ModEq.add_right Int.ModEq.add_left
disabled_tactics: simp
---

# Intro

Congruences can be added: if `a ≡ b` and `c ≡ d` modulo `n`, then `a + c ≡ b + d`.
-/

/-- If $a \equiv b$ and $c \equiv d \pmod n$, then $a + c \equiv b + d \pmod n$. -/
theorem modular_modeq_add (n a b c d : ℤ) (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
    a + c ≡ b + d [ZMOD n] := by
  hint "Work with the divisibility form of every congruence in sight."
  hint (hidden := true) "`rw [Int.modEq_iff_dvd] at *` converts the goal and all hypotheses at once."
  rw [Int.modEq_iff_dvd] at *
  hint "Each hypothesis says that a difference is a multiple of `n`. Unpack them."
  hint (hidden := true) "`obtain ⟨k, hk⟩ := h1`, then `obtain ⟨l, hl⟩ := h2`."
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  hint "Now `b - a = n * k` and `d - c = n * l`. Which multiple of `n` is
  `(b + d) - (a + c)`?"
  hint (hidden := true) "It is `n * (k + l)`: `use k + l`, then `linarith`."
  use k + l
  linarith

/-!
# Conclusion

Library: `Int.ModEq.add h1 h2`, and the special cases `h.add_right c : a + c ≡ b + c` and
`h.add_left c : c + a ≡ c + b`.
-/
