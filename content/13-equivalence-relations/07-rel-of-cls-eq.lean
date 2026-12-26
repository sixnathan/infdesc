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
id: equivalence-relations.rel-of-cls-eq
title: Same class, related elements
goal_form: intro hR a b h
---

# Intro

The converse of the previous level.
-/

/-- The equivalence class of `a`: all elements related to `a`. -/
def cls {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

/-- If $[a] = [b]$ then $a \sim b$. -/
theorem rel_of_cls_eq {X : Type*} (R : X → X → Prop) :
    Equivalence R → ∀ (a b : X), cls R a = cls R b → R a b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hR a b h`."
  intro hR a b h
  hint "Which class is `a` certainly in?"
  hint (hidden := true) "`a ∈ cls R a`, by reflexivity. Record that with `have`."
  hint (hidden := true) "Try `have ha : a ∈ cls R a := hR.refl a`."
  have ha : a ∈ cls R a := hR.refl a
  hint "Use `h` to move `ha` into the other class."
  hint (hidden := true) "After the rewrite, `ha : a ∈ cls R b`, which means `R a b`."
  hint (hidden := true) "Try `rw [h] at ha` and then `exact ha`."
  rw [h] at ha
  exact ha

/-!
# Conclusion

So `cls R a = cls R b ↔ R a b`. That is what lets a class stand in for each of its elements.

# On paper
Suppose $[a] = [b]$. By reflexivity $a \sim a$, so $a \in [a]$. Since $[a] = [b]$, also $a \in [b]$, which by definition of the class of $b$ means $a \sim b$.
-/
