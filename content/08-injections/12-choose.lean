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
id: injections.choose
title: The axiom of choice
new_tactics: choose
blocked_theorems: Function.Surjective.hasRightInverse Function.surjective_iff_hasRightInverse
---

# Intro

Suppose `f` is surjective. For each `y` there is *some* `x` with `f x = y`. To build a right
inverse `g`, we must pick one such `x` for every `y` simultaneously. That we can always do so is
the *axiom of choice*.

In Lean, the tactic `choose` does it. If `h : ∀ a, ∃ b, P a b`, then

    choose k hk using h

gives a function `k` and `hk : ∀ a, P a (k a)`.
-/

/-- Every surjection has a right inverse. -/
theorem injections_choose {X Y : Type} (f : X → Y) (hf : Function.Surjective f) :
    ∃ g : Y → X, Function.RightInverse g f := by
  hint "`hf` gives a preimage for each `y` separately; you need them all at once."
  hint (hidden := true) "`hf` says `∀ y, ∃ x, f x = y`. Apply the new tactic `choose` to it."
  hint (hidden := true) "Try `choose g hg using hf`."
  choose g hg using hf
  hint "You now have a candidate right inverse."
  hint (hidden := true) "Try `use g` then `exact hg`."
  use g
  exact hg

/-!
# Conclusion

Most mathematicians use the axiom of choice freely, and so does Lean's library. The book's
"interlude on the axiom of choice" discusses why it's an axiom at all.
-/
