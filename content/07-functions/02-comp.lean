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
id: functions.comp
title: Composition
new_tactics: dsimp
new_theorems: Function.comp_apply
new_definitions: Function.comp
disabled_tactics: simp
---

# Intro

If `f : X → Y` and `g : Y → Z`, the *composite* `g ∘ f : X → Z` (type `\o` or `\comp`) first
applies `f`, then `g`:

    Function.comp_apply : (g ∘ f) x = g (f x)

Expressions like `(g ∘ f) x` or `(fun x ↦ 2 * x) 5` are *equal by definition* to
`g (f x)` and `2 * 5`. The tactic `dsimp` ("definitional simp") performs such unfolding: it
plugs arguments into `fun`s and unfolds `∘`.
-/

/-- If $f(x) = x + 3$ and $g(x) = 2x$, then $(g \circ f)(x) = 2x + 6$. -/
theorem functions_comp :
    (fun x : ℤ ↦ 2 * x) ∘ (fun x ↦ x + 3) = (fun x ↦ 2 * x + 6) := by
  hint "Two functions are equal. How did you start last time?"
  hint (hidden := true) "`funext x`."
  funext x
  hint "The left side is a composite applied to `x`. Can you make it look plainer?"
  hint (hidden := true) "Unfold the composition and plug `x` in with the new tactic."
  hint (hidden := true) "`dsimp`."
  dsimp
  hint "What kind of statement is left?"
  hint (hidden := true) "Now it's `2 * (x + 3) = 2 * x + 6`: `ring`."
  ring

/-!
# Conclusion

`dsimp` only does steps that hold *by definition*, so it never changes the meaning of the goal.
Write `dsimp at h` to simplify a hypothesis.
-/
