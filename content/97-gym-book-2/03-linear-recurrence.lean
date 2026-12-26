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
id: gym-book-2.linear-recurrence
title: A two-term recurrence
difficulty: 2
tags: induction recurrences
needs: strong-induction
---
-/

/-- The sequence $a_0 = 4$, $a_1 = 9$, $a_n = 5a_{n-1} - 6a_{n-2}$. -/
def seqA : ℕ → ℤ
  | 0 => 4
  | 1 => 9
  | n + 2 => 5 * seqA (n + 1) - 6 * seqA n

lemma seqA_add_two (n : ℕ) : seqA (n + 2) = 5 * seqA (n + 1) - 6 * seqA n := rfl

/-- Let $a_0 = 4$, $a_1 = 9$ and $a_n = 5a_{n-1} - 6a_{n-2}$ for $n \ge 2$. Then $a_n = 3 \cdot 2^n + 3^n$ for all $n \in \mathbb{N}$. (Book, Exercise 4.3.8) -/
theorem gym_book2_linear_recurrence (n : ℕ) : seqA n = 3 * 2 ^ n + 3 ^ n := by
  hint (hidden := true) "Each term depends on the two before it: prove the formula for $n$ and $n + 1$ together."
  hint (hidden := true) "Prove `∀ n, seqA n = 3 * 2 ^ n + 3 ^ n ∧ seqA (n + 1) = 3 * 2 ^ (n + 1) + 3 ^ (n + 1)` by induction; the step uses `seqA_add_two`."
  hint (hidden := true) "Try `have h : ∀ n, seqA n = 3 * 2 ^ n + 3 ^ n ∧ seqA (n + 1) = 3 * 2 ^ (n + 1) + 3 ^ (n + 1)`."
  have h : ∀ n, seqA n = 3 * 2 ^ n + 3 ^ n ∧ seqA (n + 1) = 3 * 2 ^ (n + 1) + 3 ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [seqA_add_two, ih.1, ih.2]
      ring
  exact (h n).1

/-!
# On paper
By strong induction we prove $a_n = 3\cdot 2^n + 3^n$. For $n = 0$: $3 + 1 = 4$; for $n = 1$: $6 + 3 = 9$. For $n \ge 2$, assuming the formula for $n-1$ and $n-2$,
$$a_n = 5(3\cdot 2^{n-1} + 3^{n-1}) - 6(3\cdot 2^{n-2} + 3^{n-2}) = 3\cdot 2^{n-2}(10 - 6) + 3^{n-2}(15 - 6) = 3\cdot 2^n + 3^n.$$
-/
