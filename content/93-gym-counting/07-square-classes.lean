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
id: gym-counting.square-classes
title: Classes of equal squares
difficulty: 2
tags: relations
---
-/

/-- Under $x \sim y \iff x^2 = y^2$ on $\mathbb{Z}$, the class of $x$ is $\{x, -x\}$. -/
theorem gym_square_classes (x : ℤ) : {y : ℤ | y ^ 2 = x ^ 2} = {x, -x} := by
  hint (hidden := true) "Show the sets have the same elements. $y^2 = x^2$ means $(y - x)(y + x) = 0$."
  hint (hidden := true) "After `ext y`, `simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]` unfolds membership; `mul_eq_zero` splits the product."
  hint (hidden := true) "Try `ext y`."
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h2 : (y - x) * (y + x) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · rw [h]
    · rw [h]
      ring

/-!
# On paper
If $y = x$ or $y = -x$ then $y^2 = x^2$. Conversely, if $y^2 = x^2$ then
$(y - x)(y + x) = y^2 - x^2 = 0$. The integers have no zero divisors, so $y - x = 0$ or
$y + x = 0$, that is $y = x$ or $y = -x$. So the class of $x$ is $\{x, -x\}$: it has two elements
when $x \ne 0$ and one when $x = 0$.
-/
