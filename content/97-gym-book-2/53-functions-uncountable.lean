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
id: gym-book-2.functions-uncountable
title: ℕ^ℕ is uncountable
difficulty: 2
tags: countability diagonal
needs: countable
---
-/

/-- The set $\mathbb{N}^{\mathbb{N}}$ of all functions $\mathbb{N} \to \mathbb{N}$ is uncountable. (Book, Exercise 6.2.21) -/
theorem gym_book2_functions_uncountable : ¬ Countable (ℕ → ℕ) := by
  hint (hidden := true) "Diagonalise: given a surjection $n \\mapsto f_n$, the function $k \\mapsto f_k(k) + 1$ differs from every $f_n$ at $n$."
  hint (hidden := true) "A nonempty countable type is the image of a surjection from $\\mathbb{N}$: `exists_surjective_nat`."
  hint (hidden := true) "Try `intro h` and then `obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)`."
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hf (fun k => f k k + 1)
  have h1 := congrFun hn n
  omega

/-!
# On paper
Suppose $\mathbb{N}^{\mathbb{N}}$ were countable. It is inhabited, so there is a surjection $n \mapsto f_n$ from $\mathbb{N}$ onto it. Define $g(k) = f_k(k) + 1$. Then $g = f_n$ for some $n$, so $f_n(n) = g(n) = f_n(n) + 1$, a contradiction.
-/
