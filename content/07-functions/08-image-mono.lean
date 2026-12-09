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
id: functions.image-mono
title: Images respect subsets
new_theorems: Set.image_mono
disabled_theorems: Set.image_mono
disabled_tactics: simp
---

# Intro

To *use* `hy : y ∈ f '' A`, take out the witness: `obtain ⟨x, hx, hxy⟩ := hy` gives `x`,
`hx : x ∈ A` and `hxy : f x = y`.

A handy shortcut: when a hypothesis is an equation `f x = y` with a variable `y` on one side, the
pattern `rfl` *substitutes* it away. So `rintro y ⟨x, hx, rfl⟩` introduces an element of
`f '' A` and replaces `y` by `f x` everywhere.
-/

/-- If $A \subseteq B$ then $f[A] \subseteq f[B]$. -/
theorem functions_image_mono {X Y : Type} (f : X → Y) (A B : Set X) (h : A ⊆ B) :
    f '' A ⊆ f '' B := by
  hint "Take an element of `f '' A` and unpack it at once: `rintro y ⟨x, hx, rfl⟩`."
  rintro y ⟨x, hx, rfl⟩
  hint "Now the goal is `f x ∈ f '' B`. Give the witness `x`."
  hint (hidden := true) "`exact ⟨x, h hx, rfl⟩`, or `use x` and then `exact ⟨h hx, rfl⟩`."
  exact ⟨x, h hx, rfl⟩

/-!
# Conclusion

`rintro ... rfl` is the Lean version of "write `y = f(x)` for some `x ∈ A`".
-/
