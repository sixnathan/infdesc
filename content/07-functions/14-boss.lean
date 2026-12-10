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
id: functions.boss
title: "Boss: image of a composite"
new_theorems: Set.image_comp
disabled_theorems: Set.image_comp
disabled_tactics: simp
blocked_theorems: Set.image_image
---

# Intro

Pushing `A` forward along `g ∘ f` is the same as pushing it along `f` and then along `g`.
-/

/-- $(g \circ f)[A] = g[f[A]]$. -/
theorem functions_boss {X Y Z : Type} (f : X → Y) (g : Y → Z) (A : Set X) :
    (g ∘ f) '' A = g '' (f '' A) := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "`ext z` and `constructor`."
  ext z
  constructor
  · hint "What do you know about an element of an image?"
    hint (hidden := true) "Unpack it with `rintro`, using `rfl` for the equation."
    hint (hidden := true) "`rintro ⟨x, hx, rfl⟩`."
    rintro ⟨x, hx, rfl⟩
    hint "The goal is `(g ∘ f) x ∈ g '' (f '' A)`. What witness does it need?"
    hint (hidden := true) "Which element of `f '' A` does `g` send to `g (f x)`? And why is it
      in `f '' A`?"
    hint (hidden := true) "`exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩`."
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · hint "This time the element is in an image of an image. How much is there to unpack?"
    hint (hidden := true) "Unpack twice, with nested brackets."
    hint (hidden := true) "`rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩`."
    rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    hint "What witness, and what does `(g ∘ f) x` mean by definition?"
    hint (hidden := true) "`exact ⟨x, hx, rfl⟩`: `(g ∘ f) x` is `g (f x)` by definition."
    exact ⟨x, hx, rfl⟩

/-!
# Conclusion

Well done! Next world: functions that never send two inputs to the same output, functions that
hit everything, and how to undo a function.
-/
