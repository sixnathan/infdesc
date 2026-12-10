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
id: numbers.sq-even
title: Squares and parity
new_theorems: Int.even_or_odd'
---

# Intro

The classical proof that √2 is irrational supposes `√2 = a / b` and derives `a² = 2b²`. The
key step is that then `a` must be even.

The theorem `Int.even_or_odd' n : ∃ k, n = 2 * k ∨ n = 2 * k + 1` says that every integer is
even or odd.
-/

/-- If $a^2 = 2b^2$ for integers $a, b$, then $2 \mid a$. -/
theorem numbers_sq_even (a b : ℤ) (h : a ^ 2 = 2 * b ^ 2) : 2 ∣ a := by
  hint "Every integer is even or odd. Which theorem in your inventory gives you the two cases?"
  hint (hidden := true) "Split into the cases `a = 2k` and `a = 2k + 1` using `Int.even_or_odd' a`."
  hint (hidden := true) "Try `obtain ⟨k, hk | hk⟩ := Int.even_or_odd' a`."
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' a
  · hint "If `a = 2k`, then `k` is the witness."
    hint (hidden := true) "Try `use k`."
    use k
  · hint "Can `a` be odd when `a ^ 2 = 2 * b ^ 2`? Look for a contradiction."
    hint (hidden := true) "Substitute `hk` into `h`: an odd square cannot equal an even number."
    hint (hidden := true) "Try `rw [hk] at h`."
    rw [hk] at h
    hint "Derive an equation saying that an even number equals `-1`."
    hint (hidden := true) "`linarith` can derive `2 * (2 * k ^ 2 + 2 * k - b ^ 2) = -1` from `h` (it treats `k ^ 2` and `b ^ 2` as unknowns). Record it with `have`."
    hint (hidden := true) "Try `have h2 : 2 * (2 * k ^ 2 + 2 * k - b ^ 2) = -1 := by linarith`."
    have h2 : 2 * (2 * k ^ 2 + 2 * k - b ^ 2) = -1 := by linarith
    hint "Twice an integer is never `-1`. Which tactic knows such facts about integers?"
    hint (hidden := true) "Try `omega`."
    omega

/-!
# Conclusion

In the first case `use k` finished by itself: the remaining goal was exactly `hk`.
-/
