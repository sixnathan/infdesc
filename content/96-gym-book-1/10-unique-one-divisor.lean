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
id: gym-book-1.unique-one-divisor
title: "Exactly one positive divisor"
difficulty: 2
tags: logic divisibility uniqueness
needs: division
---
-/

/-- There is a unique natural number with exactly one positive divisor. (Book, Exercise 1.2.31(c)) -/
theorem book1_unique_one_divisor : ∃! n : ℕ, ∃! d : ℕ, 0 < d ∧ d ∣ n := by
  hint (hidden := true) "The number is $1$. For uniqueness, if $n$ has exactly one positive divisor, then $1 \\mid n$ forces that divisor to be $1$. If $n = 0$, $2$ is another divisor; if $n > 0$, so is $n$."
  hint (hidden := true) "Apply the uniqueness hypothesis to $1$, then to $2$ or to $n$, and finish with `omega`."
  hint (hidden := true) "Try `refine ⟨1, ⟨1, ⟨by norm_num, dvd_refl 1⟩, ?_⟩, ?_⟩`."
  refine ⟨1, ⟨1, ⟨by norm_num, dvd_refl 1⟩, ?_⟩, ?_⟩
  · rintro d ⟨-, hd⟩
    exact Nat.dvd_one.mp hd
  · rintro n ⟨d, ⟨hd0, hdn⟩, huniq⟩
    have h1 := huniq 1 ⟨by norm_num, one_dvd n⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · have h2 := huniq 2 ⟨by norm_num, by rw [h]; exact dvd_zero 2⟩
      omega
    · have hn := huniq n ⟨h, dvd_refl n⟩
      omega

/-!
# On paper
Existence: the only positive divisor of $1$ is $1$, since $d \mid 1$ forces $d = 1$.

Uniqueness: let $n \in \mathbb{N}$ have exactly one positive divisor $d$. Since $1 \mid n$, $d = 1$. If $n = 0$, then $2 \mid 0$, so $2 = d = 1$, which is false. So $n > 0$, and $n \mid n$ gives $n = d = 1$. Hence $1$ is the only natural number with exactly one positive divisor. (Note $0$ fails because every positive integer divides it.)
-/
