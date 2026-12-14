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
id: gym-book-3.choose-then-choose
title: "Choosing a set, then a subset"
difficulty: 3
tags: combinatorics binomial double-counting
---
-/

open Finset

/-- For $m \leq n$: $\sum_{k=m}^{n} \binom{n}{k}\binom{k}{m} = 2^{n-m}\binom{n}{m}$. (Book, Exercise 8.E.12) -/
theorem book3_choose_then_choose (m n : ℕ) (h : m ≤ n) :
    ∑ k ∈ Icc m n, n.choose k * k.choose m = 2 ^ (n - m) * n.choose m := by
  hint (hidden := true) "Both sides count pairs $B \\subseteq A \\subseteq [n]$ with $|B| = m$: choose $A$ then $B$, or $B$ first and then any subset of the other $n - m$ elements to add."
  hint (hidden := true) "Reindex with `← Finset.Ico_add_one_right_eq_Icc` and `Finset.sum_Ico_eq_sum_range` ($k = m + j$); then `Nat.choose_mul` turns each term into `n.choose m * (n - m).choose j`, and `Nat.sum_range_choose` sums the row."
  hint (hidden := true) "Try `rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]`."
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have e : ∀ j ∈ range (n + 1 - m), n.choose (m + j) * (m + j).choose m = n.choose m * (n - m).choose j := by
    intro j _
    have := Nat.choose_mul (n := n) (k := m + j) (s := m) (by omega)
    rw [show m + j - m = j by omega] at this
    exact this
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, show n + 1 - m = (n - m) + 1 by omega,
    Nat.sum_range_choose, mul_comm]

/-!
# On paper
Count pairs $(A, B)$ with $B \subseteq A \subseteq [n]$ and $|B| = m$. Choosing $|A| = k$ first, then $B$, gives
$\sum_{k=m}^{n} \binom{n}{k}\binom{k}{m}$ (smaller $k$ contribute nothing). Choosing $B$ first ($\binom{n}{m}$ ways) and then $A \setminus B$,
an arbitrary subset of the remaining $n - m$ elements ($2^{n-m}$ ways), gives $2^{n-m}\binom{n}{m}$.
-/
