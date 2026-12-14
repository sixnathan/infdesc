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
---
-/

/-- For all $n \in \mathbb{N}$, $18$ divides $7^n - 2 \cdot 4^n + 1$. (Book, Exercise 4.E.17) -/
theorem gym_book2_eighteen_divides (n : ℕ) : (18 : ℤ) ∣ 7 ^ n - 2 * 4 ^ n + 1 := by
  hint (hidden := true) "Induct. The next term is $7$ times the current one plus $6(4^k - 1)$, and $3 \\mid 4^k - 1$."
  hint (hidden := true) "`sub_dvd_pow_sub_pow 4 1 k : 4 - 1 ∣ 4 ^ k - 1 ^ k` gives $3 \\mid 4^k - 1$."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    have h3 := sub_dvd_pow_sub_pow (4 : ℤ) 1 k
    norm_num at h3
    obtain ⟨c, hc⟩ := h3
    refine ⟨7 * d + c, ?_⟩
    rw [pow_succ, pow_succ]
    linarith

/-!
# On paper
By induction on $n$. For $n = 0$: $1 - 2 + 1 = 0$. Suppose $7^k - 2\cdot 4^k + 1 = 18d$. Since $4 \equiv 1 \pmod 3$, $4^k - 1 = 3c$ for some $c$. Then
$$7^{k+1} - 2\cdot 4^{k+1} + 1 = 7(7^k - 2\cdot 4^k + 1) + 6(4^k - 1) = 126 d + 18 c,$$
which is divisible by $18$.
-/
