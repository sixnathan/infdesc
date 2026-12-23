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
id: functions.id
title: The identity function
new_theorems: Function.comp_id Function.id_comp
disabled_theorems: Function.comp_id Function.id_comp
new_definitions: id
disabled_tactics: simp norm_num tauto
---

# Intro

**Definition.** The *identity function* on $X$ is $\mathrm{id}_X \colon X \to X$ with
$\mathrm{id}_X(x) = x$ for every $x \in X$: it returns its input unchanged. Lean writes `id`, and
`id x = x`.
-/

/-- $f \circ \mathrm{id}_X = f$ and $\mathrm{id}_Y \circ f = f$. -/
theorem functions_id {X Y : Type} (f : X → Y) : f ∘ id = f ∧ id ∘ f = f := by
  hint "How many equations are there?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Two functions are equal. How do you start?"
    hint (hidden := true) "Try `funext x`."
    funext x
    hint "What is each side, by definition?"
    hint (hidden := true) "Both sides are `f x`. Try `rfl`."
    rfl
  · hint "Same as the first equation."
    hint (hidden := true) "Try `funext x`, then `rfl`."
    funext x
    rfl

/-!
# On paper

We prove each equation by function extensionality. Let $x \in X$. Then $(f \circ \mathrm{id}_X)(x) = f(\mathrm{id}_X(x)) = f(x)$, so $f \circ \mathrm{id}_X = f$. Similarly $(\mathrm{id}_Y \circ f)(x) = \mathrm{id}_Y(f(x)) = f(x)$ for every $x \in X$, so $\mathrm{id}_Y \circ f = f$.
-/
