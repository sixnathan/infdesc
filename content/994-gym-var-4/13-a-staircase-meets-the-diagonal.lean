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
tags: orders monotone well-ordering
---
-/

/-- Let $f : \mathbb{N} \to \mathbb{N}$ be monotone ($x \le y$ implies $f(x) \le f(y)$), and suppose that $f(n) \le n$ for some $n$. Then there is $k \le n$ with $f(k) = k$. -/
theorem gym_var_4_a_staircase_meets_the_diagonal (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ)
    (hn : f n ≤ n) : ∃ k ≤ n, f k = k := by
  hint (hidden := true) "Draw the graph of $f$ and the diagonal. At $n$ the graph is on or below the diagonal. Walk to the left: which point do you want?"
  hint (hidden := true) "Take the *least* $k$ with $f(k) ≤ k$. Find another number with the same property, and use that $k$ is the least."
  hint (hidden := true) "From $f(k) ≤ k$ and monotonicity, $f(f(k)) ≤ f(k)$. So $f(k)$ has the property too, hence $k ≤ f(k)$. In Lean: `Nat.find`, `Nat.find_spec`, `Nat.find_min'`."
  hint (hidden := true) "Try `have hex : ∃ k, f k ≤ k := ⟨n, hn⟩`, then `have h1 := Nat.find_spec hex`."
  have hex : ∃ k, f k ≤ k := ⟨n, hn⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ f (Nat.find hex) := Nat.find_min' hex (hf h1)
  exact ⟨Nat.find hex, Nat.find_min' hex hn, le_antisymm h1 h2⟩

/-!
# Conclusion
The whole family is in this picture: take an extreme point among those that $f$ moves in one direction, apply $f$ once more, and compare. Here the natural numbers supplied the extreme point.

# On paper
Let $P = \{k \in \mathbb{N} : f(k) \le k\}$. It contains $n$, so it is not empty, and by the well-ordering principle it has a least element $k$. In particular $k \le n$.

Since $k \in P$, $f(k) \le k$. Apply the monotone function $f$ to both sides: $f(f(k)) \le f(k)$. This says that the number $f(k)$ also belongs to $P$. As $k$ is the least element of $P$, $k \le f(k)$.

Together, $f(k) \le k$ and $k \le f(k)$, so $f(k) = k$ with $k \le n$.
-/
