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
id: gym-var-4.a-staircase-meets-the-diagonal
title: "A staircase meets the diagonal"
family: The largest point that moves up
difficulty: 2
tags: induction fixed-points monotone
needs: peano
goal_form: intro hf n hn
---
-/

/-- Let $f : \mathbb{N} \to \mathbb{N}$ be monotone ($x \le y$ implies $f(x) \le f(y)$), and suppose that $f(n) \le n$ for some $n$. Then there is $k \le n$ with $f(k) = k$. -/
theorem gym_var_4_a_staircase_meets_the_diagonal (f : ℕ → ℕ) :
    (∀ x y, x ≤ y → f x ≤ f y) → ∀ n : ℕ, f n ≤ n → ∃ k ≤ n, f k = k := by
  hint (hidden := true) "Try `intro hf n hn`."
  intro hf n hn
  hint (hidden := true) "Draw the graph of $f$ and the diagonal. At $n$ the graph is on or below the diagonal. Walk to the left: what happens one step before?"
  hint (hidden := true) "Induction on $n$. If $f(n + 1) = n + 1$, you are done. Otherwise $f(n + 1) \\le n$, and monotonicity brings $f(n)$ down too."
  hint (hidden := true) "Try `induction n with`, then in the step `by_cases h : f (m + 1) = m + 1`."
  induction n with
  | zero =>
    use 0
    constructor
    · omega
    · omega
  | succ m ih =>
    by_cases h : f (m + 1) = m + 1
    · use m + 1
    · have h1 : f m ≤ f (m + 1) := hf m (m + 1) (by omega)
      obtain ⟨k, hk, hfk⟩ := ih (by omega)
      use k
      constructor
      · omega
      · exact hfk

/-!
# Conclusion
The whole family is in this picture: start where $f$ does not move up and follow $f$ down towards the diagonal. Here each step down could be taken one number at a time.

# On paper
By induction on $n$. If $n = 0$, then $f(0) \le 0$, so $f(0) = 0$ and $k = 0$ works.

Suppose the claim holds for $n$, and let $f(n + 1) \le n + 1$. If $f(n + 1) = n + 1$, take $k = n + 1$. Otherwise $f(n + 1) \le n$, and as $f$ is monotone, $f(n) \le f(n + 1) \le n$. By the induction hypothesis there is $k \le n$ with $f(k) = k$, and $k \le n + 1$.
-/
