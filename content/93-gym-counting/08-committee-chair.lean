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
id: gym-counting.committee-chair
title: A committee and its chair
difficulty: 3
tags: binomial induction
needs: counting
blocked_theorems: Nat.add_one_mul_choose_eq Nat.choose_mul_succ_eq
---
-/

/-- For all $n, k$: $(k+1)\binom{n+1}{k+1} = (n+1)\binom{n}{k}$. -/
theorem gym_committee_chair (n : ℕ) :
    ∀ k : ℕ, (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  hint (hidden := true) "Induction on $n$, for every $k$ at once. In the step for $k = j + 1$, expand both sides with Pascal's rule and use the hypothesis for $j$ and for $j + 1$."
  hint (hidden := true) "Split $k$ with `cases k`. For $k = j + 1$: `Nat.choose_succ_succ`, the facts `ih j` and `ih (j + 1)`, then `linarith`. For $k = 0$: `Nat.choose_one_right` and `Nat.choose_zero_right`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ m ih => ...`."
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ j => rfl
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      rw [Nat.choose_one_right, Nat.choose_zero_right]
      ring
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) := Nat.choose_succ_succ m j
      rw [Nat.choose_succ_succ (m + 1) (j + 1), h3]
      rw [h3] at h1
      linarith

/-!
# On paper
Count pairs (committee $C$, chair $c \in C$) where $C$ is a $(k+1)$-subset of a set of $n+1$
people. Choosing $C$ first and then $c$ gives $\binom{n+1}{k+1}(k+1)$. Choosing the chair first
($n+1$ ways) and then the other $k$ members from the remaining $n$ people gives
$(n+1)\binom{n}{k}$. Both count the same set, so they are equal.

By induction on $n$ instead: write $c_j = \binom{m}{j}$. For $k = j + 1$, Pascal's rule and the
hypothesis for $j$ and $j + 1$ give
$$(j+2)\binom{m+2}{j+2} = (j+2)\binom{m+1}{j+1} + (j+2)\binom{m+1}{j+2}
= (c_j + c_{j+1}) + (m+1)c_j + (m+1)c_{j+1} = (m+2)\binom{m+1}{j+1}.$$
-/
