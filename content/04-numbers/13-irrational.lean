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
id: numbers.irrational
title: Irrational numbers
new_definitions: IsIrrational
new_theorems: Rat.cast_sub
---

# Intro

**Definition.** A real number is *irrational* if it is not rational, that is, not equal to any
fraction. In this level, `IsIrrational x` means `∀ q : ℚ, x ≠ q`.

Here `(q : ℝ)` is the rational number `q` regarded as a real number (a *cast*). Lean shows
casts with an arrow `↑q`. The theorem `Rat.cast_sub` says that casting respects subtraction:
`((r - q : ℚ) : ℝ) = (r : ℝ) - (q : ℝ)`.
-/

/-- A real number is irrational if it is not equal to any rational number. -/
def IsIrrational (x : ℝ) : Prop := ∀ q : ℚ, x ≠ q

/-- If $x$ is irrational and $q$ is rational, then $x + q$ is irrational. -/
theorem numbers_irrational (x : ℝ) (q : ℚ) (hx : IsIrrational x) : IsIrrational (x + q) := by
  hint "Start by unfolding the definition, in `hx` and in the goal."
  hint (hidden := true) "Try `unfold IsIrrational at hx ⊢`."
  unfold IsIrrational at hx ⊢
  hint "Let `r` be any rational number and suppose `x + q = r`. (`≠` is a negation, so `intro` works.)"
  hint (hidden := true) "Try `intro r hr`."
  intro r hr
  hint "Which rational number would `x` be equal to? Apply `hx` to it."
  hint (hidden := true) "From `x + q = r` you get `x = r - q`."
  hint (hidden := true) "Try `apply hx (r - q)`."
  apply hx (r - q)
  hint "The goal mentions the cast of a difference. Which theorem in your inventory deals with that?"
  hint (hidden := true) "Split the cast with `Rat.cast_sub`; then the goal follows linearly from `hr`."
  hint (hidden := true) "Try `rw [Rat.cast_sub]`, then `linarith`."
  rw [Rat.cast_sub]
  linarith

/-!
# Conclusion

So irrational numbers are plentiful: shift one by any rational and you get another. But we
have not yet shown that even one irrational number exists. That is where √2 comes in.
-/
