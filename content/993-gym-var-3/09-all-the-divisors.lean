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
id: gym-var-3.all-the-divisors
title: All the divisors
difficulty: 3
tags: counting sums divisibility
family: Counting in two ways
---
-/

/-- Let $d(k)$ be the number of positive divisors of $k$. For every $n \in \mathbb{N}$, $$d(1) + d(2) + \cdots + d(n) = \left\lfloor \tfrac{n}{1} \right\rfloor + \left\lfloor \tfrac{n}{2} \right\rfloor + \cdots + \left\lfloor \tfrac{n}{n} \right\rfloor.$$ (In Lean, `n / d` on naturals is $\lfloor n/d \rfloor$.) -/
theorem var3_all_the_divisors (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((Finset.Icc 1 k).filter (fun d => d ∣ k)).card
      = ∑ d ∈ Finset.Icc 1 n, n / d := by
  hint (hidden := true) "Induction on $n$ changes every term on the right. What is the left-hand side the size of?"
  hint (hidden := true) "Both sides count the pairs $(d, k)$ with $1 \\le d, k \\le n$ and $d \\mid k$. For a fixed $d$, the $k$ are $d, 2d, \\ldots$: how many are there?"
  hint (hidden := true) "To swap the sums, the inner range must not depend on $k$: first show $d(k) = \\sum_{d=1}^{n} [d \\mid k]$ for $k \\le n$ (`Finset.card_filter`, `Nat.le_of_dvd`). The multiples of `d` up to `n` are the image of `Finset.Icc 1 (n / d)` under `q ↦ d * q`; use `Nat.le_div_iff_mul_le`."
  hint (hidden := true) "Try `have h1 : ∀ k ∈ Finset.Icc 1 n, ((Finset.Icc 1 k).filter (fun d => d ∣ k)).card = ∑ d ∈ Finset.Icc 1 n, if d ∣ k then 1 else 0`."
  have h1 : ∀ k ∈ Finset.Icc 1 n, ((Finset.Icc 1 k).filter (fun d => d ∣ k)).card
      = ∑ d ∈ Finset.Icc 1 n, if d ∣ k then 1 else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsame : (Finset.Icc 1 k).filter (fun d => d ∣ k)
        = (Finset.Icc 1 n).filter (fun d => d ∣ k) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, Nat.le_of_dvd (by omega) h3⟩, h3⟩
    rw [hsame, Finset.card_filter]
  have h2 : ∀ d ∈ Finset.Icc 1 n, (∑ k ∈ Finset.Icc 1 n, if d ∣ k then 1 else 0) = n / d := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h3 : (Finset.Icc 1 n).filter (fun k => d ∣ k)
        = (Finset.Icc 1 (n / d)).image (fun q => d * q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, q, rfl⟩
        refine ⟨q, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le (by omega)] at h2
        exact ⟨⟨Nat.mul_pos (by omega) h1, by nlinarith⟩, dvd_mul_right d q⟩
    rw [← Finset.card_filter, h3, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]

/-!
# Conclusion
Same table, triangular this time: the columns available depend on the row. So before swapping you had to make the inner range constant. And one of the two counts needed arithmetic.

# On paper
Let $P$ be the set of pairs $(d, k)$ with $1 \le d \le n$, $1 \le k \le n$ and $d \mid k$. We count $P$ twice.

*By $k$.* Fix $k$ with $1 \le k \le n$. A positive divisor of $k$ is at most $k$, hence at most $n$. So the number of $d$ with $(d, k) \in P$ is exactly $d(k)$, and $|P| = \sum_{k=1}^n d(k)$.

*By $d$.* Fix $d$ with $1 \le d \le n$. The $k$ with $(d, k) \in P$ are the numbers $dq$ with $1 \le dq \le n$, that is, with $q \ge 1$ and $q \le n/d$. The integers $q$ satisfying this are $1, 2, \ldots, \lfloor n/d \rfloor$, and different $q$ give different $dq$ because $d \ne 0$. So there are $\lfloor n/d \rfloor$ such $k$, and $|P| = \sum_{d=1}^n \lfloor n/d \rfloor$.

Equating the two expressions for $|P|$ gives the claim.
-/
