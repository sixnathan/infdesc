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
needs: induction
goal_form: intro hm hn
---
-/

open Nat

/-- For $m, n \ge 2$, $(m + n)! \ne m! + n!$. (Book, Exercise 4.E.34) -/
theorem gym_book2_factorial_sum (m n : ℕ) :
    2 ≤ m → 2 ≤ n → (m + n)! ≠ m ! + n ! := by
  hint (hidden := true) "Try `intro hm hn`."
  intro hm hn
  hint (hidden := true) "Write $n = j + 1$, so $(m + n)! = (m + j + 1) \\cdot (m + j)!$ with $m + j \\ge 3$, while $m!, n! \\le (m + j)!$ by `Nat.factorial_le : m ≤ n → m ! ≤ n !`."
  hint (hidden := true) "Try `intro h`, then `cases n with | zero => omega | succ j => ...`, and rewrite `m + (j + 1)` as `(m + j) + 1` to use `Nat.factorial_succ`."
  hint (hidden := true) "With `Nat.factorial_le` for $m$ and for $j + 1$, `0 < (m + j)!` and `3 ≤ m + j`, finish with `nlinarith`."
  intro h
  cases n with
  | zero => omega
  | succ j =>
    have e : m + (j + 1) = (m + j) + 1 := by ring
    rw [e, Nat.factorial_succ] at h
    have h1 : m ≤ m + j := by omega
    have h2 : j + 1 ≤ m + j := by omega
    have hm' := Nat.factorial_le h1
    have hn' := Nat.factorial_le h2
    have hpos : 0 < (m + j)! := by positivity
    have hs : 3 ≤ m + j := by omega
    nlinarith

/-!
# On paper
Let $s = m + n - 1$; since $m, n \ge 2$ we have $s \ge 3$ and $m, n \le s$, so $m! \le s!$ and $n! \le s!$. Then
$$(m+n)! = (s+1)\, s! \ge 4\, s! > 2\, s! \ge m! + n!.$$
-/
