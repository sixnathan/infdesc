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
id: injections.surjective-of-comp
title: Surjective composites
new_theorems: Function.Surjective.of_comp
disabled_theorems: Function.Surjective.of_comp
goal_form: intro h
---

# Intro

Every output of `g ∘ f` is an output of `g`.

> `f` need not be surjective.
-/

/-- If $g \circ f$ is surjective, then $g$ is surjective. -/
theorem injections_surjective_of_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    Function.Surjective (g ∘ f) → Function.Surjective g := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Take an arbitrary element of `Z`."
  hint (hidden := true) "Try `intro z`."
  intro z
  hint "What does `h` tell you about `z`?"
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := h z`."
  obtain ⟨x, hx⟩ := h z
  hint "Which input of `g` gives `z`?"
  hint (hidden := true) "`hx : (g ∘ f) x = z` means `g (f x) = z`."
  hint (hidden := true) "Try `use f x`, then `exact hx`."
  use f x
  exact hx

/-!
# On paper

Let $z \in Z$. Since $g \circ f$ is surjective, there is $x \in X$ with $g(f(x)) = z$. Then $y = f(x)$ is an element of $Y$ with $g(y) = z$. Hence $g$ is surjective.
-/
