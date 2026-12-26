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
goal_form: intro h1 h2
---

# Intro

Congruences can be added, like equations.
-/

/-- If $a \equiv b$ and $c \equiv d \pmod n$, then $a + c \equiv b + d \pmod n$. -/
theorem modular_modeq_add (n a b c d : ℤ) :
    a ≡ b [ZMOD n] → c ≡ d [ZMOD n] → a + c ≡ b + d [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "Use the divisibility form of every congruence in sight."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd] at *`."
  rw [Int.modEq_iff_dvd] at *
  hint "Each hypothesis gives a multiple of `n`. Unpack them."
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := h1`, then `obtain ⟨l, hl⟩ := h2`."
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  hint "Which multiple of `n` is `(b + d) - (a + c)`?"
  hint (hidden := true) "Try `use k + l`, then `linarith`."
  use k + l
  linarith

/-!
# On paper

By hypothesis $a - b = nk$ and $c - d = nl$ for some integers $k, l$. Then
$$(a + c) - (b + d) = (a - b) + (c - d) = n(k + l),$$
so $n \mid (a + c) - (b + d)$, that is, $a + c \equiv b + d$ (mod $n$).
-/
