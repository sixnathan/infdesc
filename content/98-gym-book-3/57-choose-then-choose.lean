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
difficulty: 1
tags: binomial double-counting
needs: counting
goal_form: intro hsub
---
-/

open Finset

/-- Suppose $\binom{n}{m+j}\binom{m+j}{m} = \binom{n}{m}\binom{n-m}{j}$ for all $j$. Then $\sum_{k=m}^{n} \binom{n}{k}\binom{k}{m} = 2^{n-m}\binom{n}{m}$, with the sum written over $k = m + j$. (Book, Exercise 8.E.12) -/
theorem book3_choose_then_choose (m n : ℕ) :
    (∀ j, n.choose (m + j) * (m + j).choose m = n.choose m * (n - m).choose j) → (∑ j ∈ range (n - m + 1), n.choose (m + j) * (m + j).choose m = 2 ^ (n - m) * n.choose m) := by
  hint (hidden := true) "Try `intro hsub`."
  intro hsub
  hint (hidden := true) "`hsub` rewrites each term; then take out $\\binom{n}{m}$ with `Finset.mul_sum` and sum the row with `Nat.sum_range_choose`."
  hint (hidden := true) "Try `rw [Finset.sum_congr rfl (fun j _ => hsub j), ← Finset.mul_sum, Nat.sum_range_choose, mul_comm]`."
  rw [Finset.sum_congr rfl (fun j _ => hsub j), ← Finset.mul_sum, Nat.sum_range_choose, mul_comm]

/-!
# On paper
Count pairs $(A, B)$ with $B \subseteq A \subseteq [n]$ and $|B| = m$. Choosing $|A| = k$ first, then $B$, gives
$\sum_{k=m}^{n} \binom{n}{k}\binom{k}{m}$ (smaller $k$ contribute nothing). Choosing $B$ first ($\binom{n}{m}$ ways) and then $A \setminus B$,
an arbitrary subset of the remaining $n - m$ elements ($2^{n-m}$ ways), gives $2^{n-m}\binom{n}{m}$. In terms of the hypothesis,
the sum is $\binom{n}{m} \sum_{j=0}^{n-m} \binom{n-m}{j} = \binom{n}{m} 2^{n-m}$.
-/
