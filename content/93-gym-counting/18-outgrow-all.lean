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
id: gym-counting.outgrow-all
title: Outgrowing a list of sequences
difficulty: 3
tags: diagonal
needs: countable counting
---
-/

open Finset

/-- Given countably many sequences $f_0, f_1, \ldots : \mathbb{N} \to \mathbb{N}$, there is a sequence $g$ with $f_k(n) < g(n)$ whenever $k \le n$: $g$ eventually beats each $f_k$. -/
theorem gym_outgrow_all (f : ℕ → ℕ → ℕ) : ∃ g : ℕ → ℕ, ∀ k n, k ≤ n → f k n < g n := by
  hint (hidden := true) "At stage $n$, $g$ only has to beat the finitely many $f_0(n), \\ldots, f_n(n)$: take their sum plus one."
  hint (hidden := true) "One term of a sum of naturals is at most the sum: prove `∀ m k, k < m → f k n ≤ ∑ j ∈ range m, f j n` by induction on `m`, with `Finset.sum_range_succ`."
  hint (hidden := true) "Try `refine ⟨fun n => ∑ k ∈ range (n + 1), f k n + 1, ?_⟩`."
  refine ⟨fun n => ∑ k ∈ range (n + 1), f k n + 1, ?_⟩
  intro k n hkn
  have key : ∀ m k, k < m → f k n ≤ ∑ j ∈ range m, f j n := by
    intro m
    induction m with
    | zero =>
      intro k hk
      omega
    | succ m ih =>
      intro k hk
      rw [sum_range_succ]
      by_cases hkm : k < m
      · have := ih k hkm
        omega
      · have hk' : k = m := by omega
        rw [hk']
        omega
  have := key (n + 1) k (by omega)
  dsimp
  omega

/-!
# On paper
Let $g(n) = 1 + \sum_{j=0}^{n} f_j(n)$. If $k \le n$, then $f_k(n)$ is one of the nonnegative
terms of the sum, so $f_k(n) \le \sum_{j \le n} f_j(n) < g(n)$. This is a diagonal argument: on the
$n$-th column, $g$ only competes with the first $n + 1$ sequences, finitely many. In particular no
countable list of sequences can dominate every sequence.
-/
