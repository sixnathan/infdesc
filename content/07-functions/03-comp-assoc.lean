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
id: functions.comp-assoc
title: Composition is associative
new_theorems: Function.comp_assoc
disabled_theorems: Function.comp_assoc
disabled_tactics: simp
---

# Intro

Composition is associative: `(h ∘ g) ∘ f` and `h ∘ (g ∘ f)` both send `x` to `h (g (f x))`.
After `funext x`, both sides unfold to the same thing by definition, so `rfl` finishes. (If you
want to *see* that, call `dsimp` first.)
-/

/-- $(h \circ g) \circ f = h \circ (g \circ f)$. -/
theorem functions_comp_assoc {W X Y Z : Type} (f : W → X) (g : X → Y) (h : Y → Z) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := by
  hint "`funext x` first."
  funext x
  hint "Both sides are `h (g (f x))` by definition. `rfl`."
  rfl

/-!
# Conclusion

So brackets don't matter in long compositions, and Lean writes `h ∘ g ∘ f`, meaning
`h ∘ (g ∘ f)`. The library calls this `Function.comp_assoc`.
-/
