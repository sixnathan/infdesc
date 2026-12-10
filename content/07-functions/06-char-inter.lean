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
id: functions.char-inter
title: Characteristic function of an intersection
---

# Intro

`x ∈ A ∩ B` exactly when `x ∈ A` and `x ∈ B`, and `1 · 1 = 1` while anything times `0` is `0`. So
the characteristic function of an intersection is the *product* of the characteristic functions.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- $\chi_{A \cap B} = \chi_A \cdot \chi_B$. -/
theorem functions_char_inter {X : Type} (A B : Set X) :
    χ (A ∩ B) = fun x ↦ χ A x * χ B x := by
  hint "Two functions are equal. How do you start, and what is `χ`?"
  hint (hidden := true) "`funext x`, then unfold the definition."
  hint (hidden := true) "`funext x` then `unfold χ`."
  funext x
  unfold χ
  hint "The `if`s depend on facts you don't know. What can you split on?"
  hint (hidden := true) "Split on whether `x ∈ A`."
  hint (hidden := true) "`by_cases ha : x ∈ A`."
  by_cases ha : x ∈ A
  · hint "Do you know enough yet to decide every `if`?"
    hint (hidden := true) "Split on whether `x ∈ B` too."
    hint (hidden := true) "`by_cases hb : x ∈ B`."
    by_cases hb : x ∈ B
    · hint "Which way does each of the three `if`s go?"
      hint (hidden := true) "All three pick `1`; for `x ∈ A ∩ B` the proof is `⟨ha, hb⟩`."
      hint (hidden := true) "`rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]`."
      rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]
    · hint "Which way does each of the three `if`s go?"
      hint (hidden := true) "Here `x ∉ A ∩ B`. A proof of that is `fun h ↦ hb h.2`."
      hint (hidden := true) "`rw [ite_eq_right (fun h ↦ hb h.2), ite_eq_left ha, ite_eq_right hb]`."
      rw [ite_eq_right (fun h ↦ hb h.2), ite_eq_left ha, ite_eq_right hb]
  · hint "Do you need to know about `B` here?"
    hint (hidden := true) "Here `x ∉ A`, so `x ∉ A ∩ B` too (`fun h ↦ ha h.1`), whatever happens
      with `B`."
    hint (hidden := true) "`rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right ha]`, then `ring`."
    rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right ha]
    ring

/-!
# Conclusion

Similarly, `χ (Aᶜ) = 1 - χ A` (in `ℤ`), and characteristic functions let you count elements by
adding up values, an idea you'll see again in the counting worlds.
-/
