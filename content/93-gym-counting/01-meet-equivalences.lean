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
id: gym-counting.meet-equivalences
title: Two equivalences at once
difficulty: 1
tags: relations
needs: equivalence-relations
goal_form: intro hR hS
---
-/

/-- If $R$ and $S$ are equivalence relations on $X$, then so is "$x \mathrel{R} y$ and $x \mathrel{S} y$". -/
theorem gym_meet_equivalences {X : Type*} (R S : X → X → Prop) :
    Equivalence R → Equivalence S → Equivalence (fun x y => R x y ∧ S x y) := by
  hint (hidden := true) "Try `intro hR hS`."
  intro hR hS
  hint (hidden := true) "Check the three properties one at a time; each follows from the same property of `R` and of `S`."
  hint (hidden := true) "`hR.refl`, `hR.symm` and `hR.trans` give the properties of `R`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro x
    exact ⟨hR.refl x, hS.refl x⟩
  · rintro x y ⟨h1, h2⟩
    exact ⟨hR.symm h1, hS.symm h2⟩
  · rintro x y z ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨hR.trans h1 h3, hS.trans h2 h4⟩

/-!
# On paper
Write $x \sim y$ for $x \mathrel{R} y \wedge x \mathrel{S} y$. Reflexivity: $x \mathrel{R} x$ and
$x \mathrel{S} x$, so $x \sim x$. Symmetry: if $x \mathrel{R} y$ and $x \mathrel{S} y$, then
$y \mathrel{R} x$ and $y \mathrel{S} x$ by symmetry of each, so $y \sim x$. Transitivity: from
$x \sim y$ and $y \sim z$ we get $x \mathrel{R} z$ by transitivity of $R$ and $x \mathrel{S} z$ by
transitivity of $S$, so $x \sim z$. The classes of $\sim$ are the nonempty intersections of an
$R$-class with an $S$-class.
-/
