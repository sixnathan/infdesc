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
id: gym-book-3.binomial-ratio
title: "Neighbouring binomial coefficients"
difficulty: 3
tags: binomial combinatorics
needs: counting
blocked_theorems: Nat.choose_succ_right_eq Nat.add_one_mul_choose_eq Nat.choose_mul_succ_eq
---

# Intro
Written with $k + 1$ in place of the book's $k$, to avoid $\binom{n}{-1}$; for $k > n$ both sides are $0$, so no bound on $k$ is needed.
-/

/-- For $n, k \in \mathbb{N}$ with $k \leq n + 1$: $k\binom{n}{k} = (n - k + 1)\binom{n}{k - 1}$. (Book, Exercise 8.1.44) -/
theorem book3_binomial_ratio (n k : ℕ) : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  hint (hidden := true) "Subtraction in ℕ gets in the way. First prove $(k+1)\\binom{n}{k+1} + k\\binom{n}{k} = n\\binom{n}{k}$ for all $n$ and $k$, by induction on $n$ for every $k$, with Pascal's rule `Nat.choose_succ_succ'`."
  hint (hidden := true) "In the induction step, split $k$ into $0$ and $j + 1$; the induction hypothesis at $j$ and at $j + 1$ and `linarith` finish. Then treat $k \\leq n$ (write $n = k + d$) and $k > n$ separately."
  hint (hidden := true) "Try `have key : ∀ n k : ℕ, (k + 1) * n.choose (k + 1) + k * n.choose k = n * n.choose k := by`."
  have key : ∀ n k : ℕ, (k + 1) * n.choose (k + 1) + k * n.choose k = n * n.choose k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp
    | succ n ih =>
      intro k
      cases k with
      | zero => simp
      | succ j =>
        have h1 := ih j
        have h2 := ih (j + 1)
        rw [Nat.choose_succ_succ', Nat.choose_succ_succ']
        linarith
  have h := key n k
  by_cases hk : k ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [show k + d - k = d by omega]
    linarith
  · push Not at hk
    rw [show n - k = 0 by omega, zero_mul]
    nlinarith

/-!
# On paper
Count pairs $(A, a)$ with $A \subseteq [n]$, $|A| = k + 1$, $a \in A$: there are $(k+1)\binom{n}{k+1}$. Sending $(A, a)$ to
$(A \setminus \{a\}, a)$ gives a bijection with pairs $(B, a)$ where $|B| = k$ and $a \in [n] \setminus B$; there are
$\binom{n}{k}(n - k)$ of those (if $k > n$ both counts are $0$). Hence $(k+1)\binom{n}{k+1} = (n - k)\binom{n}{k}$.
-/
