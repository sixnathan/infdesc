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
id: injections.left-inverse
title: Left inverses
new_theorems: Function.LeftInverse.injective
disabled_theorems: Function.LeftInverse.injective
new_definitions: Function.LeftInverse
blocked_theorems: Function.RightInverse.injective Function.HasLeftInverse.injective
---

# Intro

**Definition.** `g : Y → X` is a *left inverse* of `f` when `g` undoes `f`:
`Function.LeftInverse g f` means `∀ x, g (f x) = x`.
-/

/-- If $f$ has a left inverse, then $f$ is injective. -/
theorem injections_left_inverse {X Y : Type} (f : X → Y) (g : Y → X)
    (hg : Function.LeftInverse g f) : Function.Injective f := by
  hint "Unfold what injectivity asks for."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "How can you get from `a` to `b`, passing through `g`?"
  hint (hidden := true) "Chain `a = g (f a) = g (f b) = b` with `calc`."
  hint (hidden := true) "Try this `calc`:

    calc a = g (f a) := (hg a).symm
      _ = g (f b) := by rw [h]
      _ = b := hg b"
  calc a = g (f a) := (hg a).symm
    _ = g (f b) := by rw [h]
    _ = b := hg b

/-!
# Conclusion

`hg a : g (f a) = a`, and `.symm` flips an equation.

# On paper

Let $a, b \in X$ and suppose $f(a) = f(b)$. Since $g(f(x)) = x$ for every $x \in X$,
$$a = g(f(a)) = g(f(b)) = b.$$
Hence $f$ is injective.
-/
