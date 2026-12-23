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
id: injections.injective
title: Injective functions
new_definitions: Function.Injective
disabled_tactics: simp norm_num nlinarith
---

# Intro

**Definition.** $f \colon X \to Y$ is *injective* (one-to-one) if different inputs give
different outputs. It is used in the contrapositive form
$$\forall a, b \in X,\ f(a) = f(b) \Rightarrow a = b$$
so each output comes from at most one input. For example $x \mapsto x^3$ on $\mathbb{R}$ is
injective, and $x \mapsto x^2$ is not: $(-1)^2 = 1^2$. Lean writes `Function.Injective f` for
`∀ a b, f a = f b → a = b`.
-/

/-- The function $x \mapsto 2x + 3$ on $\mathbb{Z}$ is injective. -/
theorem injections_injective : Function.Injective (fun x : ℤ ↦ 2 * x + 3) := by
  hint "Unfold the definition: what does the goal ask for?"
  hint (hidden := true) "Take two inputs with the same output."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "`h` still has the `fun`s in it."
  hint (hidden := true) "Try `dsimp at h`."
  dsimp at h
  hint "`h` is now a linear equation."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# On paper

Let $a, b \in \mathbb{Z}$ and suppose $2a + 3 = 2b + 3$. Subtracting $3$ from both sides gives $2a = 2b$, and dividing by $2$ gives $a = b$. Hence the function $x \mapsto 2x + 3$ is injective.
-/
