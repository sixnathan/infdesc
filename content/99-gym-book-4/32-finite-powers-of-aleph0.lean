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
id: gym-book-4.finite-powers-of-aleph0
title: "Finite powers of aleph-null"
difficulty: 2
tags: cardinal-arithmetic
needs: cardinal-arithmetic inequalities
---

# Intro

The book takes $n \ge 2$; the claim holds for every $n \in \mathbb{N}$, which also makes the induction simpler.
-/

open Cardinal

/-- For every $n \in \mathbb{N}$, $\aleph_0^n > \aleph_0$ is false; in fact $\aleph_0^n \le \aleph_0$. (Book, Exercise 10.E.51) -/
theorem book4_finite_powers_of_aleph0 (n : ℕ) : ¬ ℵ₀ < ℵ₀ ^ n := by
  hint (hidden := true) "Show $\\aleph_0^n \\le \\aleph_0$ by induction: $\\aleph_0^{n+1} = \\aleph_0^n \\cdot \\aleph_0 \\le \\aleph_0 \\cdot \\aleph_0 = \\aleph_0$."
  hint (hidden := true) "`not_lt`, `pow_succ`, `gcongr` and `aleph0_mul_aleph0`."
  hint (hidden := true) "Try `rw [not_lt]` then `induction n with`."
  rw [not_lt]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc ℵ₀ ^ n * ℵ₀ ≤ ℵ₀ * ℵ₀ := by gcongr
      _ = ℵ₀ := aleph0_mul_aleph0

/-!
# On paper
We show $\aleph_0^n \le \aleph_0$ by induction on $n$. For $n = 0$, $\aleph_0^0 = 1 \le \aleph_0$. If $\aleph_0^n \le \aleph_0$, then $\aleph_0^{n+1} = \aleph_0^n \cdot \aleph_0 \le \aleph_0 \cdot \aleph_0 = \aleph_0$, since $\mathbb{N} \times \mathbb{N}$ is countable. So $\aleph_0^n > \aleph_0$ never holds.
-/
