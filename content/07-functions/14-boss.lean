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

Pushing `A` forward along `g ∘ f` is the same as pushing it along `f` and then along `g`. You'll
need to unpack images, give witnesses, and unfold the composition (`dsimp`, or `change`).
-/

/-- $(g \circ f)[A] = g[f[A]]$. -/
theorem functions_boss {X Y Z : Type} (f : X → Y) (g : Y → Z) (A : Set X) :
    (g ∘ f) '' A = g '' (f '' A) := by
  hint "`ext z` and `constructor`."
  ext z
  constructor
  · hint "Unpack with `rintro ⟨x, hx, rfl⟩`."
    rintro ⟨x, hx, rfl⟩
    hint "The goal is `(g ∘ f) x ∈ g '' (f '' A)`. Which element of `f '' A` does `g` send to
      `g (f x)`?"
    hint (hidden := true) "`exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩`."
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · hint "Unpack twice: `rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩`."
    rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    hint (hidden := true) "`exact ⟨x, hx, rfl⟩`: `(g ∘ f) x` is `g (f x)` by definition."
    exact ⟨x, hx, rfl⟩

/-!
# Conclusion

Well done! Next world: functions that never send two inputs to the same output, functions that
hit everything, and how to undo a function.
-/
