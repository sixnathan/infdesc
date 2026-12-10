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
id: division.dvd-le
title: Divisors are not bigger
new_theorems: Nat.le_of_dvd dvd_antisymm
disabled_theorems: Nat.le_of_dvd dvd_antisymm
---

# Intro

Now we move to the natural numbers. A divisor of a *positive* number can't exceed it.

The positivity assumption matters: every number divides `0`.
-/

/-- If $a \mid b$ and $b > 0$, then $a \le b$ (for natural numbers). -/
theorem division_dvd_le (a b : ℕ) (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  hint "What does `h` give you?"
  hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := h`."
  obtain ⟨k, rfl⟩ := h
  hint "Why is `a ≤ a * k`? What must be true of `k`, given `hb`?"
  hint (hidden := true) "`hb` rules out `k = 0`, and `k ≥ 1` gives the inequality. Split on
    whether `k` is zero, with `cases k with | zero => … | succ m => …`, or with
    `rcases k with _ | m`."
  hint (hidden := true) "Try `rcases k with _ | m`."
  rcases k with _ | m
  · hint "Here `hb` says `0 < a * 0`. Is that possible?"
    hint (hidden := true) "It is absurd, and `linarith` can see it."
    linarith
  · hint "Now the goal is `a ≤ a * (m + 1)`, a nonlinear inequality."
    hint (hidden := true) "Try `nlinarith`."
    nlinarith

/-!
# Conclusion

This is `Nat.le_of_dvd : 0 < n → m ∣ n → m ≤ n`. A cousin you'll use soon is
`dvd_antisymm : m ∣ n → n ∣ m → m = n`: on ℕ, two numbers dividing each other are equal.
(On ℤ they are only equal up to sign.)
-/
