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
id: gym-book-2.subset-order
title: ⊆ is antisymmetric and transitive
difficulty: 1
tags: relations sets
needs: relations
---
-/

/-- `R` is transitive: if `x` is related to `y` and `y` to `z`, then `x` is related to `z`. -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- `R` is antisymmetric: if `x` and `y` are related both ways, then `x = y`. -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y

/-- Let $X$ be a set. Then $\subseteq$ is an antisymmetric and transitive relation on $\mathcal{P}(X)$. (Book, Exercises 5.1.34 and 5.1.39) -/
theorem gym_book2_subset_order (X : Type*) :
    IsAntisymmetric (fun U V : Set X => U ⊆ V) ∧ IsTransitive (fun U V : Set X => U ⊆ V) := by
  hint (hidden := true) "Antisymmetry is double inclusion; transitivity chases an element through."
  hint (hidden := true) "`Set.Subset.antisymm` proves `U = V` from `U ⊆ V` and `V ⊆ U`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro U V h1 h2
    exact Set.Subset.antisymm h1 h2
  · intro U V W h1 h2 x hx
    exact h2 (h1 hx)

/-!
# On paper
Antisymmetric: if $U \subseteq V$ and $V \subseteq U$ then $U$ and $V$ have the same elements, so $U = V$ by extensionality. Transitive: if $U \subseteq V \subseteq W$ and $x \in U$, then $x \in V$, so $x \in W$; hence $U \subseteq W$.
-/
