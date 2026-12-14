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

A product of `0`s and `1`s is `1` only when every factor is `1`, just as `x ∈ A ∩ B` needs
both memberships.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- $\chi_{A \cap B} = \chi_A \cdot \chi_B$. -/
theorem functions_char_inter {X : Type} (A B : Set X) :
    χ (A ∩ B) = fun x ↦ χ A x * χ B x := by
  hint "Two functions are equal. How do you start, and what is `χ`?"
  hint (hidden := true) "Compare values, then unfold the definition."
  hint (hidden := true) "Try `funext x`, then `unfold χ`."
  funext x
  unfold χ
  hint "Which unknown fact do the `if`s depend on?"
  hint (hidden := true) "Split on whether `x ∈ A`."
  hint (hidden := true) "Try `by_cases ha : x ∈ A`."
  by_cases ha : x ∈ A
  · hint "Do you know enough yet to decide every `if`?"
    hint (hidden := true) "Split on whether `x ∈ B` too."
    hint (hidden := true) "Try `by_cases hb : x ∈ B`."
    by_cases hb : x ∈ B
    · hint "Which way does each of the three `if`s go?"
      hint (hidden := true) "All three pick `1`. `⟨ha, hb⟩` proves `x ∈ A ∩ B`."
      hint (hidden := true) "Try `rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]`."
      rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]
    · hint "Which way does each of the three `if`s go?"
      hint (hidden := true) "`fun h ↦ hb h.2` proves `x ∉ A ∩ B`."
      hint (hidden := true) "Try `rw [ite_eq_right (fun h ↦ hb h.2), ite_eq_left ha, ite_eq_right hb]`."
      rw [ite_eq_right (fun h ↦ hb h.2), ite_eq_left ha, ite_eq_right hb]
  · hint "Do you need to know about `B` here?"
    hint (hidden := true) "No: `fun h ↦ ha h.1` proves `x ∉ A ∩ B`."
    hint (hidden := true) "Try `rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right ha]`, then `ring`."
    rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right ha]
    ring

/-!
# Conclusion

Likewise `χ (Aᶜ) = 1 - χ A`. And adding up the values of `χ A` counts the elements of
`A`.

# On paper

By function extensionality, let $x \in X$; we show $\chi_{A \cap B}(x) = \chi_A(x)\chi_B(x)$ by cases.

If $x \in A$ and $x \in B$, then $x \in A \cap B$, so both sides equal $1 = 1 \cdot 1$.

If $x \in A$ and $x \notin B$, then $x \notin A \cap B$, so the left side is $0$ and the right side is $1 \cdot 0 = 0$.

If $x \notin A$, then $x \notin A \cap B$, so the left side is $0$ and the right side is $0 \cdot \chi_B(x) = 0$.
-/
