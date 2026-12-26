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
id: equivalence-relations.cls-eq-of-rel
title: Related elements share a class
goal_form: intro hR a b h
---

# Intro

Related elements have the same class. Each inclusion is one use of transitivity, and one of them
needs symmetry too.
-/

/-- The equivalence class of `a`: all elements related to `a`. -/
def cls {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

/-- If $a \sim b$ then $[a] = [b]$. -/
theorem cls_eq_of_rel {X : Type*} (R : X → X → Prop) :
    Equivalence R → ∀ (a b : X), R a b → cls R a = cls R b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hR a b h`."
  intro hR a b h
  hint "Two sets are equal when they have the same elements."
  hint (hidden := true) "`ext x` compares the sets element by element."
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Split the `↔`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Introduce the hypothesis."
    hint (hidden := true) "Try `intro hx`."
    intro hx
    hint "`hx` means `R x a`, and you want `R x b`."
    hint (hidden := true) "Transitivity, with `h : R a b`."
    hint (hidden := true) "Try `exact hR.trans hx h`."
    exact hR.trans hx h
  · intro hx
    hint "Now `hx` means `R x b`, and you want `R x a`."
    hint (hidden := true) "This time you need `R b a`, which is `hR.symm h`."
    hint (hidden := true) "Try `exact hR.trans hx (hR.symm h)`."
    exact hR.trans hx (hR.symm h)

/-!
# Conclusion

This result joins your inventory as `cls_eq_of_rel`.

# On paper
Suppose $a \sim b$. We show $[a] = [b]$ by proving each set contains the other. Let $x \in [a]$, so $x \sim a$. Since $a \sim b$, transitivity gives $x \sim b$, so $x \in [b]$. Conversely let $x \in [b]$, so $x \sim b$. By symmetry $b \sim a$, and transitivity gives $x \sim a$, so $x \in [a]$. Hence $[a] = [b]$.
-/
