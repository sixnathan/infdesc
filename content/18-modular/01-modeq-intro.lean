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
id: modular.modeq-intro
title: Congruence
disabled_tactics: decide norm_num simp omega rfl tauto
---

# Intro

Fix an integer `n`. We say `a` is **congruent to `b` modulo `n`**, written `a ≡ b [ZMOD n]`,
when `n ∣ b - a`: `a` and `b` differ by a multiple of `n`. Equivalently, they leave the same
remainder on division by `n`, and that is how Lean defines it: `a % n = b % n`.

To work with the divisibility version, rewrite with

`Int.modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a`.

(Type `≡` as `\equiv`.)
-/

/-- $38 \equiv 3 \pmod 7$. -/
theorem modular_modeq_intro : (38 : ℤ) ≡ 3 [ZMOD 7] := by
  hint "A congruence is easier to work with in its divisibility form."
  hint (hidden := true) "Rewrite with `Int.modEq_iff_dvd`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`."
  rw [Int.modEq_iff_dvd]
  hint "Now `7 ∣ 3 - 38`. What is `3 - 38` as a multiple of `7`?"
  hint (hidden := true) "`3 - 38 = -35 = 7 * (-5)`, so the multiplier is `-5`."
  hint (hidden := true) "`use -5`, and if anything is left, `ring` checks the arithmetic."
  use -5
  ring

/-!
# Conclusion

The book writes this `38 ≡ 3 (mod 7)`. Lean's `[ZMOD n]` is for integers; there is also
`[MOD n]` for natural numbers.
-/
