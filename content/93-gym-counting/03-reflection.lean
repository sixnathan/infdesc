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
id: gym-counting.reflection
title: A reflection of the integers
difficulty: 1
tags: bijection
needs: injections
---
-/

/-- The map $x \mapsto 7 - x$ is a bijection $\mathbb{Z} \to \mathbb{Z}$. -/
theorem gym_reflection : Function.Bijective (fun x : ℤ => 7 - x) := by
  hint (hidden := true) "Prove injectivity and surjectivity separately. Which input is sent to `y`?"
  hint (hidden := true) "The map is its own inverse: `7 - y` is sent to `y`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro a b h
    dsimp at h
    omega
  · intro y
    use 7 - y
    ring

/-!
# On paper
Let $f(x) = 7 - x$. Injective: if $7 - a = 7 - b$ then $a = b$. Surjective: for $y \in \mathbb{Z}$,
$f(7 - y) = 7 - (7 - y) = y$. In fact $f \circ f = \mathrm{id}$, so $f$ is its own inverse, which
proves both at once.
-/
