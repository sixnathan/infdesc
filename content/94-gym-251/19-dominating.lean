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
id: gym-251.dominating
title: Beating every function
difficulty: 3
tags: diagonalization countability
---
-/

/-- For any sequence $f_0, f_1, \dots$ of functions $\mathbb{N} \to \mathbb{N}$ there is a strictly increasing $g$ with $f_n(m) < g(m)$ whenever $n \le m$: $g$ eventually beats every $f_n$. -/
theorem gym_251_dominating (f : ℕ → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n m, n ≤ m → f n m < g m := by
  hint (hidden := true) "Diagonalize with a sum: add up `f i j` over the square $i, j ≤ m$, then add `m + 1`. A bigger square has a bigger sum."
  hint (hidden := true) "Useful: `Finset.single_le_sum`, `Finset.sum_le_sum_of_subset`, `Finset.mem_product`, `Finset.mem_range`, `strictMono_nat_of_lt_succ`."
  hint (hidden := true) "Try `use fun m => ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), f p.1 p.2 + m + 1`."
  use fun m => ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), f p.1 p.2 + m + 1
  have hS : ∀ n m, n ≤ m → f n m ≤ ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), f p.1 p.2 := by
    intro n m hnm
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ => f p.1 p.2) (fun _ _ => Nat.zero_le _)
      (a := (n, m)) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
  have hmono : ∀ m, ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), f p.1 p.2
      ≤ ∑ p ∈ Finset.range (m + 1 + 1) ×ˢ Finset.range (m + 1 + 1), f p.1 p.2 := by
    intro m
    apply Finset.sum_le_sum_of_subset
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp ⊢
    omega
  constructor
  · apply strictMono_nat_of_lt_succ
    intro m
    have := hmono m
    omega
  · intro n m hnm
    have := hS n m hnm
    dsimp only
    omega

/-!
# On paper
Let $S(m) = \sum_{i, j \le m} f_i(j)$ and $g(m) = S(m) + m + 1$. If $n \le m$, the term $f_n(m)$ occurs in $S(m)$ and all terms are $\ge 0$, so $f_n(m) \le S(m) < g(m)$. The square $\{0..m\}^2$ is contained in $\{0..m+1\}^2$, so $S(m) \le S(m+1)$, and therefore $g(m) < g(m+1)$; hence $g$ is strictly increasing. In particular no $f_n$ equals $g$: like the diagonal argument, a single function escapes any countable list.
-/
