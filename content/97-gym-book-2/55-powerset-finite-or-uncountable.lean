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
id: gym-book-2.powerset-finite-or-uncountable
title: Power sets are finite or uncountable
difficulty: 3
tags: countability finite-sets
---
-/

/-- For every set $X$, $\mathcal{P}(X)$ is either finite or uncountable. (Book, Exercise 6.2.25) -/
theorem gym_book2_powerset_finite_or_uncountable (X : Type) : Finite (Set X) ∨ ¬ Countable (Set X) := by
  hint (hidden := true) "If $X$ is finite, so is $\\mathcal{P}(X)$. If $X$ is infinite, it contains a copy of $\\mathbb{N}$ (`Infinite.natEmbedding X`), so $U \\mapsto e[U]$ injects $\\mathcal{P}(\\mathbb{N})$ into $\\mathcal{P}(X)$; and $\\mathcal{P}(\\mathbb{N})$ is uncountable by Cantor."
  hint (hidden := true) "`Set.image_injective.mpr e.injective` makes `fun U => e '' U` injective; `.countable` transfers countability back. For Cantor, use `exists_surjective_nat (Set ℕ)` and the set `{k | k ∉ f k}`."
  hint (hidden := true) "Try `rcases finite_or_infinite X with hX | hX`."
  rcases finite_or_infinite X with hX | hX
  · left
    exact inferInstance
  · right
    intro hc
    have hinj : Function.Injective (fun U : Set ℕ => (Infinite.natEmbedding X) '' U) :=
      Set.image_injective.mpr (Infinite.natEmbedding X).injective
    have hN : Countable (Set ℕ) := hinj.countable
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    obtain ⟨n, hn⟩ := hf {k | k ∉ f k}
    have h2 : n ∈ f n ↔ n ∈ {k | k ∉ f k} := by rw [hn]
    by_cases hm : n ∈ f n
    · exact (h2.mp hm) hm
    · exact hm (h2.mpr hm)

/-!
# On paper
If $X$ is finite with $n$ elements, then $\mathcal{P}(X)$ is finite (it has $2^n$ elements). Suppose $X$ is infinite. Then there is an injection $e : \mathbb{N} \to X$, and $U \mapsto e[U]$ is an injection $\mathcal{P}(\mathbb{N}) \to \mathcal{P}(X)$ (if $e[U] = e[V]$ then $U = V$ since $e$ is injective). If $\mathcal{P}(X)$ were countable, so would $\mathcal{P}(\mathbb{N})$ be, and there would be a surjection $n \mapsto f_n$ from $\mathbb{N}$ onto $\mathcal{P}(\mathbb{N})$. But $D = \{k \mid k \notin f_k\}$ is not $f_n$ for any $n$: $n \in D \iff n \notin f_n$. So $\mathcal{P}(X)$ is uncountable.
-/
