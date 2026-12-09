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
id: functions.char
title: Characteristic functions
new_theorems: ite_eq_left ite_eq_right
new_definitions: χ
---

# Intro

Every subset `A` of `X` has a *characteristic function* `χ A : X → ℕ` (type `\chi`), which
answers the question "is `x` in `A`?" with `1` (yes) or `0` (no):

    χ A x = if x ∈ A then 1 else 0

The definition is given just above the theorem. To reason about it:

- `unfold χ` replaces `χ A x` by its definition;
- `by_cases h : x ∈ A` splits into the two cases;
- `rw [ite_eq_left h]` turns `if x ∈ A then a else b` into `a` when `h : x ∈ A`, and
  `rw [ite_eq_right h]` turns it into `b` when `h : x ∉ A`.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- $\chi_A(x) = 1$ if and only if $x \in A$. -/
theorem functions_char {X : Type} (A : Set X) (x : X) : χ A x = 1 ↔ x ∈ A := by
  hint "Unfold the definition with `unfold χ`."
  unfold χ
  hint "Now split on whether `x ∈ A`: `by_cases h : x ∈ A`."
  by_cases h : x ∈ A
  · hint "Here `x ∈ A`, so the `if` picks `1`. `rw [ite_eq_left h]`."
    rw [ite_eq_left h]
    hint (hidden := true) "Both sides are true: `exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩`, or
      `constructor` then `intro` twice."
    constructor
    · intro _
      exact h
    · intro _
      rfl
  · hint "Here `x ∉ A`, so the `if` picks `0`. `rw [ite_eq_right h]`."
    rw [ite_eq_right h]
    hint "Both sides are false. `constructor`, and in each direction derive a contradiction."
    constructor
    · intro h0
      hint (hidden := true) "`h0 : 0 = 1` is false: `norm_num at h0`."
      norm_num at h0
    · intro hx
      exact absurd hx h
/-!
# Conclusion

The characteristic function turns questions about sets into arithmetic, as the next level shows.
-/
