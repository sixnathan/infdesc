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
id: gym-book-4.complements-unique
title: "Complements are unique"
difficulty: 1
tags: orders lattices
needs: orders
goal_form: intro hy₁ hy₂ hz₁ hz₂
---

# Intro

In a bounded lattice, $y$ is a complement of $x$ when $x \wedge y = \bot$ and $x \vee y = \top$.
-/

/-- In a distributive lattice with $\top$ and $\bot$, if $y$ and $z$ are both complements of $x$, then $y = z$. (Book, Exercise 12.1.28) -/
theorem book4_complements_unique {α : Type} [DistribLattice α] [BoundedOrder α] (x y z : α) :
    x ⊓ y = ⊥ → x ⊔ y = ⊤ → x ⊓ z = ⊥ → x ⊔ z = ⊤ → y = z := by
  hint (hidden := true) "Try `intro hy₁ hy₂ hz₁ hz₂`."
  intro hy₁ hy₂ hz₁ hz₂
  hint (hidden := true) "$y = y \\wedge \\top = y \\wedge (x \\vee z) = (y \\wedge x) \\vee (y \\wedge z) = \\bot \\vee (y \\wedge z)$, and symmetrically $z = \\bot \\vee (z \\wedge y)$."
  hint (hidden := true) "A `calc` chain with `inf_top_eq`, `inf_sup_left` (distributivity) and `inf_comm`."
  hint (hidden := true) "Try `calc y = y ⊓ ⊤ := by rw [inf_top_eq]`."
  calc y = y ⊓ ⊤ := by rw [inf_top_eq]
    _ = y ⊓ (x ⊔ z) := by rw [hz₂]
    _ = (y ⊓ x) ⊔ (y ⊓ z) := by rw [inf_sup_left]
    _ = (x ⊓ y) ⊔ (y ⊓ z) := by rw [inf_comm y x]
    _ = (x ⊓ z) ⊔ (z ⊓ y) := by rw [hy₁, hz₁, inf_comm y z]
    _ = z ⊓ (x ⊔ y) := by rw [inf_comm x z, inf_sup_left]
    _ = z := by rw [hy₂, inf_top_eq]

/-!
# On paper
Using distributivity and the complement equations,
$$y = y \wedge \top = y \wedge (x \vee z) = (y \wedge x) \vee (y \wedge z) = \bot \vee (y \wedge z).$$
Since $x \wedge y = \bot = x \wedge z$, this equals $(x \wedge z) \vee (z \wedge y) = z \wedge (x \vee y) = z \wedge \top = z$, again by distributivity. Hence $y = z$.
-/
