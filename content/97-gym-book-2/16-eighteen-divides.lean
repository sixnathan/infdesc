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
id: gym-book-2.eighteen-divides
title: Eighteen divides
difficulty: 2
tags: induction divisibility
needs: induction
---
-/

/-- For all $n \in \mathbb{N}$, $18$ divides $7^n - 2 \cdot 4^n + 1$. (Book, Exercise 4.E.17) -/
theorem gym_book2_eighteen_divides (n : ℕ) : (18 : ℤ) ∣ 7 ^ n - 2 * 4 ^ n + 1 := by
  hint (hidden := true) "Induct. The next term is $7$ times the current one plus $6(4^k - 1)$, and $3 \\mid 4^j - 1$ for every $j$, by a second induction."
  hint (hidden := true) "Try `have h3 : ∀ j : ℕ, (3 : ℤ) ∣ 4 ^ j - 1` first, by `intro j` and `induction j with ...`."
  hint (hidden := true) "In the main step take `obtain ⟨d, hd⟩ := ih` and `obtain ⟨c, hc⟩ := h3 k`, then `use 7 * d + c`, `rw [pow_succ, pow_succ]` and `linarith`."
  have h3 : ∀ j : ℕ, (3 : ℤ) ∣ 4 ^ j - 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      use 4 * c + 1
      rw [pow_succ]
      linarith
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨c, hc⟩ := h3 k
    use 7 * d + c
    rw [pow_succ, pow_succ]
    linarith

/-!
# On paper
By induction on $n$. For $n = 0$: $1 - 2 + 1 = 0$. Suppose $7^k - 2\cdot 4^k + 1 = 18d$. By a second induction, $3 \mid 4^j - 1$ for every $j$: $4^{j+1} - 1 = 4(4^j - 1) + 3$. So $4^k - 1 = 3c$ for some $c$. Then
$$7^{k+1} - 2\cdot 4^{k+1} + 1 = 7(7^k - 2\cdot 4^k + 1) + 6(4^k - 1) = 126 d + 18 c,$$
which is divisible by $18$.
-/
