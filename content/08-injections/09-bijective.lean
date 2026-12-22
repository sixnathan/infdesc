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
id: injections.bijective
title: Bijections
new_definitions: Function.Bijective
---

# Intro

**Definition.** $f \colon X \to Y$ is *bijective* (a bijection) if it is injective and
surjective: every $y \in Y$ is the output of **exactly one** $x \in X$. It pairs off the elements
of $X$ and $Y$ with none left over on either side. For example $x \mapsto x + 1$ is a bijection
$\mathbb{Z} \to \mathbb{Z}$, but not $\mathbb{N} \to \mathbb{N}$, where $0$ is missed. Lean writes
`Function.Bijective f` for `Function.Injective f ∧ Function.Surjective f`.
-/

/-- The function $x \mapsto 3 - x$ on $\mathbb{Z}$ is a bijection. -/
theorem injections_bijective : Function.Bijective (fun x : ℤ ↦ 3 - x) := by
  hint "A bijection is two properties at once."
  hint (hidden := true) "Split into injective and surjective."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Injective: proceed as in this world's first level."
    hint (hidden := true) "Take equal outputs, plug in, and solve."
    hint (hidden := true) "Try `intro a b h`, `dsimp at h`, then `linarith`."
    intro a b h
    dsimp at h
    linarith
  · hint "Surjective: take an arbitrary `y`."
    hint (hidden := true) "Try `intro y`."
    intro y
    hint "Which input does the function send to `y`?"
    hint (hidden := true) "Solve `3 - x = y` for `x`."
    hint (hidden := true) "Try `use 3 - y`, then `dsimp` and `ring`."
    use 3 - y
    dsimp
    ring

/-!
# Conclusion

A bijection pairs up domain and codomain exactly. That is how sizes of sets get compared.

# On paper

Let $f(x) = 3 - x$. We show that $f$ is injective and surjective.

Injective: if $3 - a = 3 - b$, then adding $a + b - 3$ to both sides gives $b = a$.

Surjective: let $y \in \mathbb{Z}$ and put $x = 3 - y$. Then $f(x) = 3 - (3 - y) = y$.

Hence $f$ is a bijection.
-/
