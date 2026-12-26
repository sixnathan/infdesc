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
id: injections.injective-of-comp
title: Injective composites
new_theorems: Function.Injective.of_comp
disabled_theorems: Function.Injective.of_comp
goal_form: intro h
---

# Intro

If `f` merged two inputs, `g ∘ f` would merge them too.

> `g` need not be injective.
-/

/-- If $g \circ f$ is injective, then $f$ is injective. -/
theorem injections_injective_of_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    Function.Injective (g ∘ f) → Function.Injective f := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Unfold what injectivity of `f` asks for."
  hint (hidden := true) "Try `intro a b hab`."
  intro a b hab
  hint "Which hypothesis can conclude `a = b`?"
  hint (hidden := true) "Injectivity of `g ∘ f`. Compare `(g ∘ f) a` and `(g ∘ f) b`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "How does `hab` help with the composite?"
  hint (hidden := true) "Unfold `∘` with `dsimp`, then rewrite with `hab`."
  hint (hidden := true) "Try `dsimp`, then `rw [hab]`."
  dsimp
  rw [hab]

/-!
# On paper

Let $a, b \in X$ and suppose $f(a) = f(b)$. Applying $g$ to both sides gives $g(f(a)) = g(f(b))$, that is, $(g \circ f)(a) = (g \circ f)(b)$. Since $g \circ f$ is injective, $a = b$. Hence $f$ is injective.
-/
