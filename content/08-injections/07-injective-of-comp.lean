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
---

# Intro

If `g ∘ f` is injective, then `f` must be injective: if `f` merged two inputs, `g ∘ f` would too.
(But `g` needn't be injective!)
-/

/-- If $g \circ f$ is injective, then $f$ is injective. -/
theorem injections_injective_of_comp {X Y Z : Type} (f : X → Y) (g : Y → Z)
    (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  hint "Unfold what injectivity of `f` asks for."
  hint (hidden := true) "Try `intro a b hab`."
  intro a b hab
  hint "Which hypothesis can conclude `a = b`?"
  hint (hidden := true) "Injectivity of `g ∘ f`: to show `a = b`, it's enough to show
    `(g ∘ f) a = (g ∘ f) b`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "The goal is `(g ∘ f) a = (g ∘ f) b`, and you know `hab : f a = f b`."
  hint (hidden := true) "Unfold `∘` with `dsimp` and rewrite with `hab`."
  hint (hidden := true) "Try `dsimp` then `rw [hab]`."
  dsimp
  rw [hab]

/-!
# Conclusion

The library has this as `Function.Injective.of_comp`.
-/
