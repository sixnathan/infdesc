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
id: gym-book-2.last-digit-six
title: Powers ending in 6
difficulty: 1
tags: induction digits
needs: induction
goal_form: intro ha hn
---
-/

/-- Let $a \in \mathbb{N}$ have last decimal digit $6$. Then $a^n$ has last digit $6$ for all $n \ge 1$. (Book, Exercise 4.E.12) -/
theorem gym_book2_last_digit_six (a n : ℕ) :
    a % 10 = 6 → 1 ≤ n → a ^ n % 10 = 6 := by
  hint (hidden := true) "Try `intro ha hn`."
  intro ha hn
  hint (hidden := true) "Induct from $n = 1$. The last digit of a product depends only on the last digits: `Nat.mul_mod a b n : a * b % n = (a % n) * (b % n) % n`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => ... | succ k hk ih => ...`."
  hint (hidden := true) "In the step, `rw [pow_succ, Nat.mul_mod, ih, ha]`."
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, ha]
  | succ k hk ih =>
    rw [pow_succ, Nat.mul_mod, ih, ha]

/-!
# On paper
By induction on $n \ge 1$. For $n = 1$, $a^1 = a$ ends in $6$. Suppose $a^k \equiv 6 \pmod{10}$. Then $a^{k+1} = a^k \cdot a \equiv 6 \cdot 6 = 36 \equiv 6 \pmod{10}$, so $a^{k+1}$ ends in $6$.
-/
