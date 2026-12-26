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
id: gym-var-1.one-from-each-pair
title: "One from each pair"
difficulty: 2
tags: diagonal sets
family: Diagonal arguments
needs: countable
---
-/

/-- Let $A_0, A_1, A_2, \dots$ be any sequence of subsets of $\mathbb{N}$. There is a set $B \subseteq \mathbb{N}$ which contains exactly one of $2n$ and $2n+1$ for every $n$, and which is none of the $A_n$. -/
theorem gym_var1_one_from_each_pair (A : ℕ → Set ℕ) :
    ∃ B : Set ℕ, (∀ n, 2 * n ∈ B ↔ 2 * n + 1 ∉ B) ∧ ∀ n, B ≠ A n := by
  hint (hidden := true) "You make one free choice for each $n$. You also have one set to avoid for each $n$. Which choice should take care of $A_n$?"
  hint (hidden := true) "Put $2n$ into $B$ exactly when $2n$ is not in $A_n$, and use $2n+1$ to keep the pairs right."
  hint (hidden := true) "As one condition on $m$: ($m$ is even) if and only if $2\\lfloor m/2 \\rfloor$ is not in $A_{\\lfloor m/2 \\rfloor}$. Try `use {m | m % 2 = 0 ↔ 2 * (m / 2) ∉ A (m / 2)}`."
  have heven : ∀ n, 2 * n ∈ {m | m % 2 = 0 ↔ 2 * (m / 2) ∉ A (m / 2)} ↔ 2 * n ∉ A n := by
    intro n
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    simp [h2]
  have hodd : ∀ n, 2 * n + 1 ∈ {m | m % 2 = 0 ↔ 2 * (m / 2) ∉ A (m / 2)} ↔ 2 * n ∈ A n := by
    intro n
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [h1, h2]
  use {m | m % 2 = 0 ↔ 2 * (m / 2) ∉ A (m / 2)}
  constructor
  · intro n
    rw [heven, hodd]
  · intro n hB
    have h := heven n
    rw [hB] at h
    tauto

/-!
# Conclusion
The diagonal argument in its plainest form: the $n$-th choice defeats the $n$-th set. The extra condition on pairs only meant that the diagonal had to run through the even numbers.

# On paper
Let $B$ contain, for each $n$, the number $2n$ if $2n \notin A_n$, and the number $2n+1$ if $2n \in A_n$, and nothing else. Every natural number is $2n$ or $2n+1$ for exactly one $n$, so this defines $B$.

Pairs: if $2n \notin A_n$, then $2n \in B$ and $2n+1 \notin B$. If $2n \in A_n$, then $2n \notin B$ and $2n+1 \in B$. Either way exactly one of the two is in $B$, that is, $2n \in B \iff 2n+1 \notin B$.

Not on the list: suppose $B = A_n$ for some $n$. By construction $2n \in B \iff 2n \notin A_n$, and $A_n = B$, so $2n \in B \iff 2n \notin B$, which is impossible. Hence $B \neq A_n$ for every $n$.
-/
