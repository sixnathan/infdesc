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
id: gym-var-3.a-run-of-terms
title: A run of consecutive terms
difficulty: 2
tags: pigeonhole sums divisibility
family: The pigeonhole principle
---
-/

/-- Let $n \ge 1$ and let $a_0, a_1, \ldots, a_{n-1}$ be integers. Some nonempty run of consecutive terms $a_i + a_{i+1} + \cdots + a_{i+m-1}$ (with $m \ge 1$ and $i + m \le n$) has a sum divisible by $n$. -/
theorem var3_a_run_of_terms (n : ℕ) (hn : 0 < n) (a : ℕ → ℤ) :
    ∃ i m, 0 < m ∧ i + m ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.range m, a (i + k) := by
  hint (hidden := true) "There are about $n^2/2$ runs, but they are not independent. Can you write every run's sum using only a few numbers?"
  hint (hidden := true) "A run's sum is a difference of two partial sums $s_j - s_i$, where $s_j = a_0 + \\cdots + a_{j-1}$. How many partial sums are there, counting $s_0 = 0$, and how many remainders modulo $n$?"
  hint (hidden := true) "Find `i ≠ j` in `Fin (n + 1)` whose partial sums have the same remainder: the box of `i` is `(∑ k ∈ Finset.range i, a k) % n`, as an element of `Fin n` (`Int.emod_nonneg`, `Int.emod_lt_of_pos`). `Finset.sum_range_add` splits a partial sum."
  hint (hidden := true) "Try `have hn' : (0 : ℤ) < n := by exact_mod_cast hn`."
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have key : ∃ i j : Fin (n + 1), i ≠ j ∧
      (∑ k ∈ Finset.range i, a k) % n = (∑ k ∈ Finset.range j, a k) % n := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => (⟨((∑ k ∈ Finset.range i, a k) % n).toNat, by
        have h1 := Int.emod_nonneg (∑ k ∈ Finset.range i, a k) hn'.ne'
        have h2 := Int.emod_lt_of_pos (∑ k ∈ Finset.range i, a k) hn'
        omega⟩ : Fin n)) (by simp)
    have h' := congrArg Fin.val h
    have h1 := Int.emod_nonneg (∑ k ∈ Finset.range i, a k) hn'.ne'
    have h2 := Int.emod_nonneg (∑ k ∈ Finset.range j, a k) hn'.ne'
    refine ⟨i, j, hij, ?_⟩
    dsimp at h'
    omega
  have done : ∀ i j : ℕ, i < j → j ≤ n →
      (∑ k ∈ Finset.range i, a k) % n = (∑ k ∈ Finset.range j, a k) % n →
      ∃ i m, 0 < m ∧ i + m ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.range m, a (i + k) := by
    intro i j hij hj h
    refine ⟨i, j - i, by omega, by omega, ?_⟩
    have hs := Finset.sum_range_add a i (j - i)
    rw [show i + (j - i) = j by omega] at hs
    have hd := Int.ModEq.dvd h
    rw [hs] at hd
    simp at hd
    exact hd
  obtain ⟨i, j, hij, h⟩ := key
  have hi := i.isLt
  have hj := j.isLt
  have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact done i j hlt (by omega) h
  · exact done j i hlt (by omega) h.symm

/-!
# Conclusion
Still objects and boxes, with remainders as boxes. New: the objects are not the given numbers. With $n$ terms and $n$ remainders the principle fails; with the $n + 1$ partial sums it works.

# On paper
For $0 \le j \le n$ let $s_j = a_0 + a_1 + \cdots + a_{j-1}$, so $s_0 = 0$. These are $n + 1$ integers, and a remainder on division by $n$ takes only $n$ values. Hence there are two different indices, say $i < j$, such that $s_i$ and $s_j$ leave the same remainder, that is $n \mid s_j - s_i$.

Put $m = j - i$. Then $m \ge 1$ and $i + m = j \le n$. Cancelling the common terms,
$$s_j - s_i = a_i + a_{i+1} + \cdots + a_{j-1} = \sum_{k=0}^{m-1} a_{i+k}.$$
So the run of $m$ consecutive terms starting at $a_i$ has a sum divisible by $n$.
-/
