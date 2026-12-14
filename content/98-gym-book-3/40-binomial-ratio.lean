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
difficulty: 1
tags: combinatorics binomial
---

# Intro
Written with $k + 1$ in place of the book's $k$, to avoid $\binom{n}{-1}$; for $k > n$ both sides are $0$, so no bound on $k$ is needed.
-/

/-- For $n, k \in \mathbb{N}$ with $k \leq n + 1$: $k\binom{n}{k} = (n - k + 1)\binom{n}{k - 1}$. (Book, Exercise 8.1.44) -/
theorem book3_binomial_ratio (n k : ℕ) : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  hint (hidden := true) "Count pairs (a $(k+1)$-subset, one marked element of it) and pairs (a $k$-subset, one element outside it): adding or removing the marked element matches them up."
  hint (hidden := true) "Mathlib's `Nat.choose_succ_right_eq n k` is `n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`."
  hint (hidden := true) "Try `have h := Nat.choose_succ_right_eq n k`."
  have h := Nat.choose_succ_right_eq n k
  rw [mul_comm, h, mul_comm]

/-!
# On paper
Count pairs $(A, a)$ with $A \subseteq [n]$, $|A| = k + 1$, $a \in A$: there are $(k+1)\binom{n}{k+1}$. Sending $(A, a)$ to
$(A \setminus \{a\}, a)$ gives a bijection with pairs $(B, a)$ where $|B| = k$ and $a \in [n] \setminus B$; there are
$\binom{n}{k}(n - k)$ of those (if $k > n$ both counts are $0$). Hence $(k+1)\binom{n}{k+1} = (n - k)\binom{n}{k}$.
-/
