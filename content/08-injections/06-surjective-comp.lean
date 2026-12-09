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
id: injections.surjective-comp
title: Composing surjections
new_theorems: Function.Surjective.comp
disabled_theorems: Function.Surjective.comp
blocked_theorems: Function.Surjective.of_comp_iff
---

# Intro

If `f` hits everything in `Y` and `g` hits everything in `Z`, then `g ∘ f` hits everything in
`Z`. Work backwards from `z`: first find `y` with `g y = z`, then `x` with `f x = y`.
-/

/-- If $f$ and $g$ are surjective, so is $g \circ f$. -/
theorem injections_surjective_comp {X Y Z : Type} (f : X → Y) (g : Y → Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  hint "Take `z`: `intro z`."
  intro z
  hint "Get `y` with `g y = z`: `obtain ⟨y, hy⟩ := hg z`."
  obtain ⟨y, hy⟩ := hg z
  hint "Now get `x` with `f x = y`."
  obtain ⟨x, hx⟩ := hf y
  hint "`x` is the input you need."
  use x
  hint (hidden := true) "The goal is `(g ∘ f) x = z`. `dsimp` then `rw [hx, hy]`."
  dsimp
  rw [hx, hy]

/-!
# Conclusion

Compare with injections: composites of injections are injective, composites of surjections are
surjective.
-/
