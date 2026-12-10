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

Bigger sets have bigger images.

To *use* a hypothesis `h : b ∈ g '' S`, take out the witness: `obtain ⟨a, ha, hab⟩ := h` gives
`a`, `ha : a ∈ S` and `hab : g a = b`.

A handy shortcut: when a hypothesis is an equation `g a = b` with a variable `b` on one side, the
pattern `rfl` *substitutes* it away. So `rintro b ⟨a, ha, rfl⟩` introduces an element of
`g '' S` and replaces `b` by `g a` everywhere.
-/

/-- If $A \subseteq B$ then $f[A] \subseteq f[B]$. -/
theorem functions_image_mono {X Y : Type} (f : X → Y) (A B : Set X) (h : A ⊆ B) :
    f '' A ⊆ f '' B := by
  hint "What does `⊆` ask you to do? What do you know about an element of an image?"
  hint (hidden := true) "Take an element of `f '' A` and unpack it at once with `rintro` and the
    `rfl` pattern."
  hint (hidden := true) "`rintro y ⟨x, hx, rfl⟩`."
  rintro y ⟨x, hx, rfl⟩
  hint "Now the goal is `f x ∈ f '' B`. What witness does it need?"
  hint (hidden := true) "The witness is `x`; and `h` moves `hx` into `B`."
  hint (hidden := true) "`exact ⟨x, h hx, rfl⟩`, or `use x` and then `exact ⟨h hx, rfl⟩`."
  exact ⟨x, h hx, rfl⟩

/-!
# Conclusion

`rintro ... rfl` is the Lean version of "write `y = f(x)` for some `x ∈ A`".
-/
