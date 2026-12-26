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
id: gym-counting.diagonal-plus-one
title: Sequences cannot be listed
difficulty: 2
tags: countability diagonal
needs: countable
---
-/

/-- No function $f : \mathbb{N} \to \mathbb{N}^{\mathbb{N}}$ is onto: some sequence of naturals is not of the form $f(n)$. -/
theorem gym_diagonal_plus_one (f : ℕ → (ℕ → ℕ)) : ¬ Function.Surjective f := by
  hint (hidden := true) "Diagonalise: build a sequence whose $k$-th term differs from the $k$-th term of $f(k)$."
  hint (hidden := true) "Take $g(k) = f(k)(k) + 1$, get $n$ with $f(n) = g$ from surjectivity, and evaluate at $n$ with `congrFun`."
  hint (hidden := true) "Try `intro hf`."
  intro hf
  obtain ⟨n, hn⟩ := hf (fun k => f k k + 1)
  have h := congrFun hn n
  omega

/-!
# On paper
Suppose $f$ is onto. Define $g(k) = f(k)(k) + 1$. Then $g = f(n)$ for some $n$, and evaluating at
$n$ gives $f(n)(n) = g(n) = f(n)(n) + 1$, which is impossible. So $g$ is not in the list, and
$\mathbb{N}^{\mathbb{N}}$ is uncountable.
-/
