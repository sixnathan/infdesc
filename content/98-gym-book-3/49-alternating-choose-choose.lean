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
id: gym-book-3.alternating-choose-choose
title: "An alternating sum of products of binomials"
difficulty: 2
tags: alternating-sums binomial
needs: alternating-sums
goal_form: intro hl hsub
---

# Intro
The book omits a hypothesis: for $\ell = n$ the sum is $(-1)^n$. We assume $\ell < n$. The terms with $k < \ell$ are $0$, as $\binom{k}{\ell} = 0$, so the sum is written from $k = \ell$, with $k = \ell + j$.
-/

open Finset

/-- Suppose $\binom{n}{\ell+j}\binom{\ell+j}{\ell} = \binom{n}{\ell}\binom{n-\ell}{j}$ for all $j$. Then for $\ell < n$: $\sum_{k=\ell}^{n} (-1)^k \binom{n}{k}\binom{k}{\ell} = 0$. (Book, Exercise 8.2.27) -/
theorem book3_alternating_choose_choose (n l : ℕ) :
    l < n → (∀ j, n.choose (l + j) * (l + j).choose l = n.choose l * (n - l).choose j) → (∑ j ∈ range (n - l + 1), (-1 : ℤ) ^ (l + j) * ((n.choose (l + j) : ℤ) * ((l + j).choose l : ℤ)) = 0) := by
  hint (hidden := true) "Try `intro hl hsub`."
  intro hl hsub
  hint (hidden := true) "By `hsub`, each term is $(-1)^\\ell\\binom{n}{\\ell}$ times a term of the alternating sum of row $n - \\ell \\geq 1$, which is $0$."
  hint (hidden := true) "Rewrite the terms with `Finset.sum_congr rfl`, take out the constant with `Finset.mul_sum`, then `Int.alternating_sum_range_choose`."
  hint (hidden := true) "Try `have e : ∀ j ∈ range (n - l + 1), (-1 : ℤ) ^ (l + j) * ((n.choose (l + j) : ℤ) * ((l + j).choose l : ℤ)) = (-1) ^ l * (n.choose l : ℤ) * ((-1) ^ j * ((n - l).choose j : ℤ)) := by`."
  have e : ∀ j ∈ range (n - l + 1), (-1 : ℤ) ^ (l + j) * ((n.choose (l + j) : ℤ) * ((l + j).choose l : ℤ))
      = (-1) ^ l * (n.choose l : ℤ) * ((-1) ^ j * ((n - l).choose j : ℤ)) := by
    intro j _
    have h : ((n.choose (l + j) : ℤ) * ((l + j).choose l : ℤ)) = (n.choose l : ℤ) * ((n - l).choose j : ℤ) := by
      exact_mod_cast hsub j
    rw [h, pow_add]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  have : n - l ≠ 0 := by omega
  simp [this]

/-!
# On paper
If $k < \ell$ then $\binom{k}{\ell} = 0$. For $k = \ell + j$, choosing a $k$-subset of $[n]$ and then an $\ell$-subset of it is the same as
choosing the $\ell$-subset first and then $j$ more elements from the other $n - \ell$: $\binom{n}{k}\binom{k}{\ell} = \binom{n}{\ell}\binom{n-\ell}{j}$.
So the sum is $(-1)^\ell \binom{n}{\ell} \sum_{j=0}^{n-\ell} (-1)^j \binom{n-\ell}{j} = (-1)^\ell\binom{n}{\ell}(1-1)^{n-\ell} = 0$, as $n - \ell \geq 1$.
-/
