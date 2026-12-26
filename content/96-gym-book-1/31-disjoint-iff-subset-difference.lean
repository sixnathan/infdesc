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
id: gym-book-1.disjoint-iff-subset-difference
title: "Disjointness as a subset"
difficulty: 2
tags: sets disjoint
needs: set-operations
goal_form: intro hU
---

# Intro

Disjoint means $U \cap V = \emptyset$. (The book also assumes $V \subseteq X$; it is not needed.)
-/

/-- Let $X$ be a set and $U \subseteq X$. Then $U$ and $V$ are disjoint if and only if $U \subseteq X \setminus V$. (Book, Exercise 2.E.4) -/
theorem book1_disjoint_iff_subset_difference {α : Type} (X U V : Set α) :
    U ⊆ X → (U ∩ V = ∅ ↔ U ⊆ X \ V) := by
  hint (hidden := true) "Try `intro hU`."
  intro hU
  hint (hidden := true) "($\\Rightarrow$) $x \\in U$ lies in $X$, and $x \\in V$ would put $x$ in $U \\cap V = \\emptyset$. ($\\Leftarrow$) An element of $U \\cap V$ would be in $V$ and in $X \\setminus V$."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h x hx
    refine ⟨hU hx, fun hv ↦ ?_⟩
    have hm : x ∈ U ∩ V := ⟨hx, hv⟩
    rw [h] at hm
    exact hm
  · intro h
    ext x
    constructor
    · rintro ⟨hu, hv⟩
      exact absurd hv (h hu).2
    · intro hx
      exact absurd hx (Set.notMem_empty x)

/-!
# On paper
($\Rightarrow$) Let $x \in U$. Then $x \in X$ since $U \subseteq X$. If $x \in V$, then $x \in U \cap V = \emptyset$, impossible; so $x \notin V$ and $x \in X \setminus V$.

($\Leftarrow$) If $x \in U \cap V$, then $x \in U \subseteq X \setminus V$, so $x \notin V$, contradicting $x \in V$. Hence $U \cap V = \emptyset$.
-/
