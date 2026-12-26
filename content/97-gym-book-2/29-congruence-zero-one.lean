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
id: gym-book-2.congruence-zero-one
title: Congruence modulo 0 and 1
difficulty: 1
tags: relations congruence
needs: equivalence-relations
---
-/

/-- Let $a, b \in \mathbb{Z}$. Then $a \equiv b \pmod 0$ exactly when $a = b$, and $a \equiv b \pmod 1$ always. (Book, Exercise 5.2.10) -/
theorem gym_book2_congruence_zero_one (a b : ℤ) : (a ≡ b [ZMOD 0] ↔ a = b) ∧ a ≡ b [ZMOD 1] := by
  hint (hidden := true) "$0 \\mid b - a$ means $b - a = 0$; $1$ divides everything."
  hint (hidden := true) "`Int.modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a`; `zero_dvd_iff`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, zero_dvd_iff]`."
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, zero_dvd_iff]
  constructor
  · constructor
    · intro h
      linarith
    · intro h
      rw [h, sub_self]
  · exact one_dvd _

/-!
# On paper
By definition $a \equiv b \pmod n$ means $n \mid b - a$. Now $0 \mid b - a$ means $b - a = 0 \cdot k = 0$ for some $k$, that is $a = b$. And $1 \mid b - a$ always holds, since $b - a = 1 \cdot (b - a)$.
-/
