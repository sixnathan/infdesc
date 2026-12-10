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
id: injections.injective-comp
title: Composing injections
new_theorems: Function.Injective.comp
disabled_theorems: Function.Injective.comp
blocked_theorems: Function.Injective.of_comp_iff
---

# Intro

A hypothesis `hp : Function.Injective p` is a function too: from `h : p u = p v`, it gives
`hp h : u = v`. And `apply hp` turns a goal `u = v` into `p u = p v`.
-/

/-- If $f$ and $g$ are injective, so is $g \circ f$. -/
theorem injections_injective_comp {X Y Z : Type} (f : X → Y) (g : Y → Z)
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  hint "Unfold what injectivity of `g ∘ f` asks for."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "`h : (g ∘ f) a = (g ∘ f) b`, that is `g (f a) = g (f b)`. Which hypothesis can
    conclude `a = b`?"
  hint (hidden := true) "To prove `a = b`, it's enough to prove `f a = f b`, by injectivity of
    `f`."
  hint (hidden := true) "Try `apply hf`."
  apply hf
  hint "Do the same again, one function further out."
  hint (hidden := true) "To prove `f a = f b`, it's enough to prove `g (f a) = g (f b)`."
  hint (hidden := true) "Try `apply hg` then `exact h`."
  apply hg
  exact h

/-!
# Conclusion

This is `Function.Injective.comp` in the library: `hg.comp hf : Function.Injective (g ∘ f)`.
-/
