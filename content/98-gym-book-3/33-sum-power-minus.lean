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
id: gym-book-3.sum-power-minus
title: "p divides (a + b)^p − a − b"
difficulty: 1
tags: fermat modular number-theory
needs: modular
goal_form: intro hp
---
-/

/-- For $a, b \in \mathbb{N}$ and a positive prime $p$, $p \mid (a + b)^p - a - b$. (Book, Exercise 7.E.30, for natural $a, b$) -/
theorem book3_sum_power_minus (a b p : ℕ) :
    p.Prime → (p : ℤ) ∣ ((a : ℤ) + b) ^ p - a - b := by
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint (hidden := true) "Which theorem from the story says something about $x^p$ modulo $p$?"
  hint (hidden := true) "Fermat's little theorem for $x = a + b$: try `have h1 := fermat_little p hp (a + b)`, then `push_cast at h1`."
  have h1 := fermat_little p hp (a + b)
  push_cast at h1
  hint (hidden := true) "Turn the congruence into divisibility: try `rw [show ((a : ℤ) + b) ^ p - a - b = ((a : ℤ) + b) ^ p - (a + b) by ring]`, then `exact Int.modEq_iff_dvd.mp h1.symm`."
  rw [show ((a : ℤ) + b) ^ p - a - b = ((a : ℤ) + b) ^ p - (a + b) by ring]
  exact Int.modEq_iff_dvd.mp h1.symm

/-!
# On paper
Let $x = a + b$. By Fermat's little theorem $x^p \equiv x \pmod p$, i.e. $p \mid x^p - x = (a + b)^p - a - b$.
-/
