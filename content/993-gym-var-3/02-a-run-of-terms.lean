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
difficulty: 3
tags: pigeonhole divisibility
family: The pigeonhole principle
needs: counting division
goal_form: intro hn a
---
-/

/-- Let $n \ge 1$ and let $a_0, a_1, \ldots, a_{n-1}$ be natural numbers. Some nonempty run of consecutive terms $a_i + a_{i+1} + \cdots + a_{i+m-1}$ (with $m \ge 1$ and $i + m \le n$) has a sum divisible by $n$. -/
theorem var3_a_run_of_terms (n : ℕ) :
    0 < n → ∀ (a : ℕ → ℕ), ∃ i m, 0 < m ∧ i + m ≤ n ∧ n ∣ ∑ k ∈ Finset.range m, a (i + k) := by
  hint (hidden := true) "Try `intro hn a`."
  intro hn a
  hint (hidden := true) "A library fact you may need: `a ≡ b [MOD n]` means `a % n = b % n`, and `Nat.modEq_iff_dvd' : a ≤ b → (a ≡ b [MOD n] ↔ n ∣ b - a)`."
  hint (hidden := true) "There are about $n^2/2$ runs, but they are not independent. Can you write every run's sum using only a few numbers?"
  hint (hidden := true) "A run's sum is a difference of two partial sums $s_j - s_i$, where $s_j = a_0 + \\cdots + a_{j-1}$. How many partial sums are there, counting $s_0 = 0$, and how many remainders modulo $n$?"
  hint (hidden := true) "First split a partial sum, by induction on `m` with `Finset.sum_range_succ`: try `have hsplit : ∀ i m, ∑ k ∈ Finset.range (i + m), a k = ∑ k ∈ Finset.range i, a k + ∑ k ∈ Finset.range m, a (i + k)`."
  have hsplit : ∀ i m, ∑ k ∈ Finset.range (i + m), a k
      = ∑ k ∈ Finset.range i, a k + ∑ k ∈ Finset.range m, a (i + k) := by
    intro i m
    induction m with
    | zero => rw [Finset.sum_range_zero, add_zero, add_zero]
    | succ m ih =>
      rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  hint (hidden := true) "Pigeons: `j ∈ Finset.range (n + 1)`. Holes: `Finset.range n`. The hole of `j` is `(∑ k ∈ Finset.range j, a k) % n` (`Nat.mod_lt`)."
  have hcard : (Finset.range n).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, Finset.card_range]
    omega
  have hmaps : Set.MapsTo (fun j => (∑ k ∈ Finset.range j, a k) % n)
      (Finset.range (n + 1)) (Finset.range n) := by
    intro j hj
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hn
  obtain ⟨i, hi, j, hj, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  hint (hidden := true) "The two cases `i < j` and `j < i` are alike. Try proving `have done : ∀ i j, i < j → j ≤ n → (∑ k ∈ Finset.range i, a k) % n = (∑ k ∈ Finset.range j, a k) % n → ∃ i m, 0 < m ∧ i + m ≤ n ∧ n ∣ ∑ k ∈ Finset.range m, a (i + k)` first."
  have done : ∀ i j, i < j → j ≤ n →
      (∑ k ∈ Finset.range i, a k) % n = (∑ k ∈ Finset.range j, a k) % n →
      ∃ i m, 0 < m ∧ i + m ≤ n ∧ n ∣ ∑ k ∈ Finset.range m, a (i + k) := by
    intro i j hij hj h
    refine ⟨i, j - i, by omega, by omega, ?_⟩
    have hs := hsplit i (j - i)
    rw [show i + (j - i) = j by omega] at hs
    have hd := (Nat.modEq_iff_dvd' (by omega)).mp h
    rw [hs, show ∀ x y : ℕ, x + y - x = y from fun x y => by omega] at hd
    exact hd
  rcases (show i < j ∨ j < i by omega) with hlt | hlt
  · exact done i j hlt (by omega) h
  · exact done j i hlt (by omega) h.symm

/-!
# Conclusion
Still objects and holes, with remainders as holes. New: the objects are not the given numbers. With $n$ terms and $n$ remainders the principle fails; with the $n + 1$ partial sums it works.

# On paper
For $0 \le j \le n$ let $s_j = a_0 + a_1 + \cdots + a_{j-1}$, so $s_0 = 0$. These are $n + 1$ numbers, and a remainder on division by $n$ takes only $n$ values. Hence there are two different indices, say $i < j$, such that $s_i$ and $s_j$ leave the same remainder, that is $n \mid s_j - s_i$.

Put $m = j - i$. Then $m \ge 1$ and $i + m = j \le n$. Cancelling the common terms,
$$s_j - s_i = a_i + a_{i+1} + \cdots + a_{j-1} = \sum_{k=0}^{m-1} a_{i+k}.$$
So the run of $m$ consecutive terms starting at $a_i$ has a sum divisible by $n$.
-/
