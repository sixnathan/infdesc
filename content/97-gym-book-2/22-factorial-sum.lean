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
id: gym-book-2.factorial-sum
title: (m + n)! versus m! + n!
difficulty: 2
tags: induction factorials
---
-/

open Nat

/-- Always, sometimes or never: for $m, n \ge 2$, $(m + n)! = m! + n!$. Never. (Book, Exercise 4.E.34) -/
theorem gym_book2_factorial_sum (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : (m + n)! ≠ m ! + n ! := by
  hint (hidden := true) "Let $s = m + n - 1 \\ge 3$. Then $m!, n! \\le s!$, while $(m+n)! = (s + 1) \\cdot s! \\ge 4 \\cdot s!$."
  hint (hidden := true) "Use `Nat.factorial_succ`, `Nat.factorial_le` and `Nat.factorial_pos`, then `nlinarith`."
  hint (hidden := true) "Try `obtain ⟨s, hs⟩ : ∃ s, m + n = s + 1 := ⟨m + n - 1, by omega⟩`."
  obtain ⟨s, hs⟩ : ∃ s, m + n = s + 1 := ⟨m + n - 1, by omega⟩
  intro h
  rw [hs, Nat.factorial_succ] at h
  have hm' : m ! ≤ s ! := Nat.factorial_le (by omega)
  have hn' : n ! ≤ s ! := Nat.factorial_le (by omega)
  have hpos := Nat.factorial_pos s
  have hs3 : 3 ≤ s := by omega
  nlinarith

/-!
# On paper
Never. Let $s = m + n - 1$; since $m, n \ge 2$ we have $s \ge 3$ and $m, n \le s$, so $m! \le s!$ and $n! \le s!$. Then
$$(m+n)! = (s+1)\, s! \ge 4\, s! > 2\, s! \ge m! + n!.$$
-/
