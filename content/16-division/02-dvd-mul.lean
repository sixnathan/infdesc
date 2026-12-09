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
id: division.dvd-mul
title: Multiples of multiples
new_theorems: dvd_mul_right dvd_mul_left Dvd.dvd.mul_right Dvd.dvd.mul_left
disabled_theorems: dvd_mul_right dvd_mul_left Dvd.dvd.mul_right Dvd.dvd.mul_left
---

# Intro

If `a` divides `b`, then `a` divides every multiple of `b`.

Informally: write `b = a * k`. Then `b * c = a * (k * c)`, so `k * c` is the witness.

In Lean, unpack the hypothesis with `obtain ⟨k, hk⟩ := h`. A handy trick: if you write `rfl`
instead of a name for the equation, as in `obtain ⟨k, rfl⟩ := h`, Lean replaces `b` by
`a * k` everywhere, which saves a rewrite.
-/

/-- If $a \mid b$ then $a \mid bc$. -/
theorem division_dvd_mul (a b c : ℤ) (h : a ∣ b) : a ∣ b * c := by
  hint "Start by unpacking `h`: it gives you some `k` with `b = a * k`."
  hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := h`."
  obtain ⟨k, rfl⟩ := h
  hint "Now the goal is `a ∣ a * k * c`. Which multiplier of `a` gives `a * k * c`?"
  hint (hidden := true) "`use k * c`, then `ring` finishes the algebra."
  use k * c
  ring

/-!
# Conclusion

This is the pattern for almost every divisibility proof: unpack the hypotheses, `use` a
witness, and let `ring` check the algebra.

From now on you may use the library versions:

- `dvd_mul_right a b : a ∣ a * b` and `dvd_mul_left a b : a ∣ b * a`;
- `h.mul_right c : a ∣ b * c` and `h.mul_left c : a ∣ c * b` when `h : a ∣ b`.
-/
