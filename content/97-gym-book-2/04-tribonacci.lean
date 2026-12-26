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
id: gym-book-2.tribonacci
title: Tribonacci numbers
difficulty: 2
tags: induction recurrences
needs: strong-induction
goal_form: intro hn
---
-/

/-- The Tribonacci numbers: $t_0 = t_1 = 0$, $t_2 = 1$, $t_{n+3} = t_{n+2} + t_{n+1} + t_n$. -/
def trib : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => trib (n + 2) + trib (n + 1) + trib n

lemma trib_add_three (n : ℕ) : trib (n + 3) = trib (n + 2) + trib (n + 1) + trib n := rfl

/-- Let $t_0 = 0$, $t_1 = 0$, $t_2 = 1$ and $t_n = t_{n-1} + t_{n-2} + t_{n-3}$ for $n \ge 3$. Then $t_n \le 2^{n-3}$ for all $n \ge 3$. (Book, Exercise 4.3.9) -/
theorem gym_book2_tribonacci (n : ℕ) :
    3 ≤ n → trib n ≤ 2 ^ (n - 3) := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Strong induction with three base cases $n = 3, 4, 5$; then $t_n \\le 2^{n-4} + 2^{n-5} + 2^{n-6} \\le 2^{n-3}$."
  hint (hidden := true) "Prove `∀ m, trib (m + 3) ≤ 2 ^ m ∧ trib (m + 4) ≤ 2 ^ (m + 1) ∧ trib (m + 5) ≤ 2 ^ (m + 2)` by induction on `m`."
  hint (hidden := true) "Try `have h : ∀ m, trib (m + 3) ≤ 2 ^ m ∧ trib (m + 4) ≤ 2 ^ (m + 1) ∧ trib (m + 5) ≤ 2 ^ (m + 2)`."
  have h : ∀ m, trib (m + 3) ≤ 2 ^ m ∧ trib (m + 4) ≤ 2 ^ (m + 1) ∧ trib (m + 5) ≤ 2 ^ (m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨by decide, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨h2, h3, ?_⟩
      rw [show k + 1 + 5 = k + 3 + 3 by ring, trib_add_three, show k + 3 + 2 = k + 5 by ring,
        show k + 3 + 1 = k + 4 by ring]
      rw [show k + 1 + 2 = k + 3 by ring, pow_succ, pow_succ, pow_succ]
      rw [pow_succ, pow_succ] at h3
      rw [pow_succ] at h2
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 3 = m by omega]
  exact (h m).1

/-!
# On paper
We prove $t_n \le 2^{n-3}$ for $n \ge 3$ by strong induction. The base cases are $t_3 = 1 \le 1$, $t_4 = 2 \le 2$, $t_5 = 4 \le 4$. For $n \ge 6$, the induction hypothesis applies to $n-1, n-2, n-3 \ge 3$, so
$$t_n = t_{n-1} + t_{n-2} + t_{n-3} \le 2^{n-4} + 2^{n-5} + 2^{n-6} = 7 \cdot 2^{n-6} \le 8 \cdot 2^{n-6} = 2^{n-3}.$$
-/
