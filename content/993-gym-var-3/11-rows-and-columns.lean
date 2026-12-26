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
id: gym-var-3.rows-and-columns
title: Rows and columns
difficulty: 3
tags: series double-counting counterexample
family: Counting in two ways
needs: series
---
-/

/-- There is a table of integers $w(i, j)$, $i, j \in \mathbb{N}$, such that every row adds up to $0$, the first column ($j = 0$) adds up to $1$ and every other column adds up to $0$. (A row or column "adds up to $s$" if the sum of its first $n$ entries equals $s$ for all large enough $n$.) -/
theorem var3_rows_and_columns :
    ∃ w : ℕ → ℕ → ℤ,
      (∀ i, ∃ N, ∀ n ≥ N, ∑ j ∈ Finset.range n, w i j = 0) ∧
      (∀ j, ∃ N, ∀ n ≥ N, ∑ i ∈ Finset.range n, w i j = if j = 0 then 1 else 0) := by
  hint (hidden := true) "Library facts you may need: `Finset.sum_sub_distrib : ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`, `Finset.sum_ite_eq' : (∑ x ∈ s, if x = a then b x else 0) = if a ∈ s then b a else 0`, and `Finset.sum_ite_eq`, the same with `a = x`."
  hint (hidden := true) "The first column needs a $1$ somewhere. That row must then contain a $-1$; which column has to repair that?"
  hint (hidden := true) "Continue the repairs for ever: $1$s on the diagonal and $-1$s just to the right of it."
  hint (hidden := true) "Use `w i j = (if j = i then 1 else 0) - (if j = i + 1 then 1 else 0)`. Split each sum, then evaluate the pieces. For the columns treat `j = 0` separately."
  hint (hidden := true) "Try `refine ⟨fun i j => (if j = i then 1 else 0) - (if j = i + 1 then 1 else 0), ?_, ?_⟩`."
  refine ⟨fun i j => (if j = i then 1 else 0) - (if j = i + 1 then 1 else 0), ?_, ?_⟩
  · intro i
    refine ⟨i + 2, fun n hn => ?_⟩
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [show i < n by omega, show i + 1 < n by omega]
  · intro j
    refine ⟨j + 1, fun n hn => ?_⟩
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    cases j with
    | zero => simp [show 0 < n by omega]
    | succ j => simp [show j + 1 < n by omega, show j < n by omega]

/-!
# Conclusion
So far the total was the same by rows and by columns. This table has total $0$ by rows and $1$ by columns, although each single row and column is a finite sum. Finiteness of the whole table was a real hypothesis.

# On paper
Let $w(i, i) = 1$ and $w(i, i + 1) = -1$ for every $i \in \mathbb{N}$, and $w(i, j) = 0$ in all other cases.

*Rows.* Row $i$ has exactly two nonzero entries, $1$ in column $i$ and $-1$ in column $i + 1$. For $n \ge i + 2$ the first $n$ entries include both, so their sum is $1 - 1 = 0$.

*Columns.* An entry $w(i, 0)$ is nonzero only if $0 = i$ or $0 = i + 1$, so only for $i = 0$, where it is $1$. Hence the first $n$ entries of column $0$ add up to $1$ for all $n \ge 1$. For $j \ge 1$, column $j$ has exactly two nonzero entries: $w(j, j) = 1$ and $w(j - 1, j) = -1$. For $n \ge j + 1$ both are among the first $n$ entries, and the sum is $0$.
-/
