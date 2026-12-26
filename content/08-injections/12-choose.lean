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
goal_form: intro hf
---

# Intro

For each `y` some `x` has `f x = y`. A right inverse picks one such `x` for every `y` at once.
That this is always possible is the *axiom of choice*. From `h : ∀ a, ∃ b, P a b`,

```
choose k hk using h
```

gives a function `k` and `hk : ∀ a, P a (k a)`.
-/

/-- Every surjection has a right inverse. -/
theorem injections_choose {X Y : Type} (f : X → Y) :
    Function.Surjective f → ∃ g : Y → X, Function.RightInverse g f := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "`hf` gives one preimage per `y`. You need all at once."
  hint (hidden := true) "Apply `choose` to `hf : ∀ y, ∃ x, f x = y`."
  hint (hidden := true) "Try `choose g hg using hf`."
  choose g hg using hf
  hint "You now have a candidate right inverse."
  hint (hidden := true) "Try `use g`, then `exact hg`."
  use g
  exact hg

/-!
# Conclusion

Mathematicians use choice freely, and so does Lean's library.

> The book's interlude on the axiom of choice asks why it is an axiom at all.

# On paper

Since $f$ is surjective, for each $y \in Y$ the set $\{ x \in X \mid f(x) = y \}$ is nonempty. By the axiom of choice, we may choose one element $g(y)$ of this set for every $y \in Y$ simultaneously. This defines a function $g \colon Y \to X$ with $f(g(y)) = y$ for all $y \in Y$, so $g$ is a right inverse of $f$.
-/
