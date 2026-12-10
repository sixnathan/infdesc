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
id: strong-induction.even-of-even-sq
title: Even squares
new_theorems: Nat.even_or_odd
provides: true
blocked_theorems: Nat.even_pow Nat.even_pow' Nat.even_mul
---

# Intro

One ingredient for the boss: if $a^2$ is even, so is $a$.

Recall that `Even n` means `∃ r, n = r + r`, and `Odd n` means `∃ k, n = 2 * k + 1`.
The new fact `Nat.even_or_odd a : Even a ∨ Odd a` says every natural number is one or the other.
-/

/-- If $a^2$ is even then $a$ is even. -/
theorem even_of_even_sq (a : ℕ) (h : Even (a ^ 2)) : Even a := by
  hint "`a` is either even or odd."
  hint (hidden := true) "Split into cases with `Nat.even_or_odd a`."
  hint (hidden := true) "Try `rcases Nat.even_or_odd a with ha | ha`."
  rcases Nat.even_or_odd a with ha | ha
  · exact ha
  · hint "The odd case should be impossible. Unpack the hypotheses."
    hint (hidden := true) "Write `a` as `2 * k + 1` with `obtain ⟨k, rfl⟩ := ha`, and unpack `h`
      too."
    hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := ha` and then `obtain ⟨m, hm⟩ := h`."
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨m, hm⟩ := h
    hint "`hm : (2 * k + 1) ^ 2 = m + m`. Why is that impossible?"
    hint (hidden := true) "Expanded, the square is `4 * (k ^ 2 + k) + 1`, which is odd. State
      that with `have` and `ring`."
    hint (hidden := true) "Try `have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring`."
    have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    hint "Use `e` in `hm`."
    hint (hidden := true) "After `rw [e] at hm`, `omega` can see the contradiction, treating
      `k ^ 2` as an unknown."
    hint (hidden := true) "Try `rw [e] at hm` and then `omega`."
    rw [e] at hm
    omega

/-!
# Conclusion

`obtain ⟨k, rfl⟩` replaces `a` by `2 * k + 1` everywhere: the pattern `rfl` substitutes the
equation away instead of naming it.
-/
