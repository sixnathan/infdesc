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
id: gym-book-2.positive-integers
title: The positive integers are countably infinite
difficulty: 1
tags: countability bijections
needs: cardinality
---

# Intro

A set is *countably infinite* if there is a bijection from $\mathbb{N}$ to it. The positive integers are the subtype `{z : ℤ // 0 < z}`.
-/

/-- The set of positive integers is countably infinite. (Book, Exercise 6.2.4) -/
theorem gym_book2_positive_integers : ∃ f : ℕ → {z : ℤ // 0 < z}, Function.Bijective f := by
  hint (hidden := true) "Shift by one: $n \\mapsto n + 1$, with inverse $z \\mapsto z - 1$. `(z - 1).toNat` is $z - 1$ as a natural number when $z \\ge 1$."
  hint (hidden := true) "Try `use fun n => ⟨n + 1, by positivity⟩`, then `constructor`. For injectivity, `intro m n h` and `simp at h`."
  hint (hidden := true) "For surjectivity, `rintro ⟨z, hz⟩`, `use (z - 1).toNat`, then `ext`, `dsimp` and `omega`."
  use fun n => ⟨n + 1, by positivity⟩
  constructor
  · intro m n h
    simp at h
    exact h
  · rintro ⟨z, hz⟩
    use (z - 1).toNat
    ext
    dsimp
    omega

/-!
# On paper
Define $f : \mathbb{N} \to \mathbb{Z}^+$ by $f(n) = n + 1$, which is positive. It is injective: $m + 1 = n + 1$ gives $m = n$. It is surjective: a positive integer $z$ has $z - 1 \in \mathbb{N}$ and $f(z - 1) = z$. So $f$ is a bijection.
-/
