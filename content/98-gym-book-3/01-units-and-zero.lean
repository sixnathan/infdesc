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
id: gym-book-3.units-and-zero
title: "Divisibility by 1, −1 and 0"
difficulty: 2
tags: divisibility number-theory
needs: division
---
-/

/-- For every integer $a$: $1 \mid a$, $-1 \mid a$ and $a \mid 0$. Moreover $a \mid 1$ if and only if $a = \pm 1$, and $0 \mid a$ if and only if $a = 0$. (Book, Exercise 7.1.7) -/
theorem book3_units_and_zero :
    (∀ a : ℤ, 1 ∣ a ∧ -1 ∣ a ∧ a ∣ 0) ∧ (∀ a : ℤ, a ∣ 1 ↔ a = 1 ∨ a = -1) ∧
      (∀ a : ℤ, 0 ∣ a ↔ a = 0) := by
  hint (hidden := true) "A fact not met in the story: `Int.eq_one_or_neg_one_of_mul_eq_one : z * w = 1 → z = 1 ∨ z = -1`."
  hint (hidden := true) "Give a witness for each divisibility: $a = 1 \\cdot a = (-1)(-a)$ and $0 = a \\cdot 0$. If $a \\mid 1$ then $ak = 1$, so $a$ is $\\pm 1$; if $0 \\mid a$ then $a = 0 \\cdot k$."
  hint (hidden := true) "Try `refine ⟨fun a => ⟨⟨a, by ring⟩, ⟨-a, by ring⟩, ⟨0, by ring⟩⟩, fun a => ⟨fun h => ?_, fun h => ?_⟩, fun a => ⟨fun h => ?_, fun h => ⟨0, by rw [h]; ring⟩⟩⟩`."
  refine ⟨fun a => ⟨⟨a, by ring⟩, ⟨-a, by ring⟩, ⟨0, by ring⟩⟩, fun a => ⟨fun h => ?_, fun h => ?_⟩,
    fun a => ⟨fun h => ?_, fun h => ⟨0, by rw [h]; ring⟩⟩⟩
  · obtain ⟨k, hk⟩ := h
    exact Int.eq_one_or_neg_one_of_mul_eq_one hk.symm
  · rcases h with rfl | rfl
    · exact ⟨1, by ring⟩
    · exact ⟨-1, by ring⟩
  · obtain ⟨k, hk⟩ := h
    rw [hk]
    ring

/-!
# On paper
$a = 1 \cdot a = (-1)\cdot(-a)$ and $0 = a \cdot 0$ give the first three facts. If $a \mid 1$, say $ak = 1$,
then $|a|\,|k| = 1$ with $|a|, |k|$ natural numbers, so $|a| = 1$, i.e. $a = \pm 1$; conversely $1 = 1 \cdot 1 = (-1)(-1)$.
If $0 \mid a$ then $a = 0 \cdot k = 0$; conversely $0 = 0 \cdot 0$. So the integers dividing $1$ are $\pm 1$,
and only $0$ is divisible by $0$.
-/
