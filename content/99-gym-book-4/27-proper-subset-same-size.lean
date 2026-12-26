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
id: gym-book-4.proper-subset-same-size
title: "A proper subset of the same size"
difficulty: 2
tags: cardinality
needs: cardinality
---
-/

open Cardinal

/-- The statement "if $U \subsetneq X$ then $|U| < |X|$" is false. (Book, Exercise 10.E.45) -/
theorem book4_proper_subset_same_size : ¬ ∀ (α : Type) (U X : Set α), U ⊂ X → #U < #X := by
  hint (hidden := true) "Hilbert's hotel: inside $\\mathbb{N}$, the positive numbers (the range of $n \\mapsto n + 1$) form a proper subset of the same size."
  hint (hidden := true) "`Set.ssubset_iff_subset_ne`; $0$ is not a successor. Then `mk_range_eq _ Nat.succ_injective` and `mk_univ` rewrite both sides to `#ℕ`."
  hint (hidden := true) "Try `intro h` then `have hss : Set.range Nat.succ ⊂ (Set.univ : Set ℕ)`."
  intro h
  have hss : Set.range Nat.succ ⊂ (Set.univ : Set ℕ) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
    intro he
    have : 0 ∈ Set.range Nat.succ := by
      rw [he]
      exact Set.mem_univ 0
    obtain ⟨n, hn⟩ := this
    omega
  have := h ℕ _ _ hss
  rw [mk_range_eq _ Nat.succ_injective, mk_univ] at this
  exact lt_irrefl _ this

/-!
# On paper
Let $X = \mathbb{N}$ and $U = \{n + 1 \mid n \in \mathbb{N}\}$. Then $U \subseteq X$, and $U \ne X$ because $0 \notin U$. The map $n \mapsto n + 1$ is a bijection $\mathbb{N} \to U$ (it is injective, and onto $U$ by definition), so $|U| = |\mathbb{N}| = |X|$. Thus $U \subsetneq X$ but $|U| \not< |X|$.
-/
