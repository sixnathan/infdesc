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
id: gym-book-2.binomial-not-positive
title: Choosing too many
difficulty: 2
tags: binomial induction
needs: induction
blocked_theorems: Nat.choose_eq_zero_of_lt Nat.choose_eq_zero_iff Nat.choose_pos
---
-/

/-- Not every binomial coefficient is positive: $\binom{n}{k} = 0$ whenever $n < k$. (Book, Exercise 4.E.25) -/
theorem gym_book2_binomial_not_positive (n : ℕ) : ∀ k : ℕ, n < k → n.choose k = 0 := by
  hint (hidden := true) "Induct on $n$, keeping $k$ arbitrary, and split $k$ into $0$ or $j + 1$. Pascal's rule gives $\\binom{n+1}{j+1} = \\binom{n}{j} + \\binom{n}{j+1}$, and both have $n$ below the bottom number."
  hint (hidden := true) "Try `induction n with`, and in each case `intro k hk` and `cases k with | zero => ... | succ j => ...`."
  hint (hidden := true) "In the step, get `hj : n < j` and `hj1 : n < j + 1` by `omega`, then `rw [Nat.choose_succ_succ, ih j hj, ih (j + 1) hj1]`."
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ j =>
      have hj : n < j := by omega
      have hj1 : n < j + 1 := by omega
      rw [Nat.choose_succ_succ, ih j hj, ih (j + 1) hj1]

/-!
# On paper
By induction on $n$, for all $k > n$ at once. For $n = 0$ and $k \ge 1$, $\binom{0}{k} = 0$ by definition: there is no way to choose $k$ elements from the empty set. Suppose $\binom{n}{k} = 0$ for all $k > n$, and let $k > n + 1$, so $k = j + 1$ with $j > n$. By Pascal's rule
$$\binom{n+1}{j+1} = \binom{n}{j} + \binom{n}{j+1} = 0 + 0 = 0.$$
-/
