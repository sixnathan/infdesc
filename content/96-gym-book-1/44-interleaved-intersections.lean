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
id: gym-book-1.interleaved-intersections
title: "Interleaved families"
difficulty: 2
tags: sets indexed-families
needs: set-operations
goal_form: intro h1 h2
---
-/

/-- Let $\{A_i\}_{i \in \mathbb{N}}$ and $\{B_j\}_{j \in \mathbb{N}}$ be families of sets such that for each $i$ there is $j \ge i$ with $B_j \subseteq A_i$, and for each $j$ there is $i \ge j$ with $A_i \subseteq B_j$. Then $\bigcap_i A_i = \bigcap_j B_j$. (Book, Exercise 2.E.20) -/
theorem book1_interleaved_intersections {α : Type} (A B : ℕ → Set α) :
    (∀ i, ∃ j ≥ i, B j ⊆ A i) → (∀ j, ∃ i ≥ j, A i ⊆ B j) → (⋂ i, A i = ⋂ j, B j) := by
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint (hidden := true) "An element of every $A_i$ lies in each $B_j$, because some $A_i$ sits inside $B_j$. The conditions $j ≥ i$ are not needed."
  hint (hidden := true) "Try `ext x`, then `simp only [Set.mem_iInter]` and `constructor`."
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx j
    obtain ⟨i, -, hi⟩ := h2 j
    exact hi (hx i)
  · intro hx i
    obtain ⟨j, -, hj⟩ := h1 i
    exact hj (hx j)

/-!
# On paper
Let $x \in \bigcap_i A_i$ and let $j \in \mathbb{N}$. By the second condition there is $i$ with $A_i \subseteq B_j$; since $x \in A_i$, $x \in B_j$. So $x \in \bigcap_j B_j$. Symmetrically, if $x \in \bigcap_j B_j$ and $i \in \mathbb{N}$, the first condition gives $j$ with $B_j \subseteq A_i$, so $x \in A_i$. By double containment the intersections are equal. (The inequalities $j \ge i$, $i \ge j$ play no role.)
-/
