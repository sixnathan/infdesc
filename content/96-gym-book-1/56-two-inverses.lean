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
id: gym-book-1.two-inverses
title: "Two inverses"
difficulty: 1
tags: composition inverses
needs: functions
---
-/

/-- The inverse of $f : \mathbb{R} \to \mathbb{R}$, $f(x) = \frac{2x + 1}{3}$ is $y \mapsto \frac{3y - 1}{2}$, and $g : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$, $g(X) = \mathbb{N} \setminus X$ is its own inverse. (Book, Exercise 3.2.39) -/
theorem book1_two_inverses : ((fun y : ℝ ↦ (3 * y - 1) / 2) ∘ (fun x ↦ (2 * x + 1) / 3) = id ∧
      (fun x : ℝ ↦ (2 * x + 1) / 3) ∘ (fun y ↦ (3 * y - 1) / 2) = id) ∧
    ((fun A : Set ℕ ↦ Set.univ \ A) ∘ (fun A ↦ Set.univ \ A) = id) := by
  hint (hidden := true) "Check both composites of the first pair at each point: they are algebra. For $g$, $n \\in \\mathbb{N} \\setminus (\\mathbb{N} \\setminus X)$ iff $n \\in X$."
  hint (hidden := true) "Use `funext`, `simp only [Function.comp_apply, id]` and `ring`; for the sets add `ext n` and simplify with `Set.mem_sdiff`."
  hint (hidden := true) "Try `refine ⟨⟨?_, ?_⟩, ?_⟩`."
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext x
    simp only [Function.comp_apply, id]
    ring
  · funext y
    simp only [Function.comp_apply, id]
    ring
  · funext A
    ext n
    simp only [Function.comp_apply, id, Set.mem_sdiff, Set.mem_univ, true_and, not_not]

/-!
# On paper
For $f$, let $h(y) = \frac{3y - 1}{2}$. Then
$h(f(x)) = \frac{(2x + 1) - 1}{2} = x$ and $f(h(y)) = \frac{(3y - 1) + 1}{3} = y$, so $h$ is a two-sided inverse.

For $g$: $n \in g(g(X))$ iff $n \notin \mathbb{N} \setminus X$ iff $n \in X$ (as $n \in \mathbb{N}$). So $g(g(X)) = X$ for all $X$, and $g$ is its own inverse.
-/
