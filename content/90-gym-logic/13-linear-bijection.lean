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
id: gym-logic.linear-bijection
title: A bijection of the lattice
difficulty: 2
tags: bijective integers
needs: injections
---
-/

/-- The map $\mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$, $(a, b) \mapsto (a + b,\ a + 2b)$, is a bijection. -/
theorem gym_linear_bijection :
    Function.Bijective (fun p : ℤ × ℤ ↦ (p.1 + p.2, p.1 + 2 * p.2)) := by
  hint (hidden := true) "Injective: subtract the two coordinate equations. Surjective: solve $a + b = u$, $a + 2b = v$ for $(a, b)$."
  hint (hidden := true) "Try `constructor`."
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hb : b = d := by linarith
    have ha : a = c := by linarith
    rw [ha, hb]
  · rintro ⟨u, v⟩
    hint (hidden := true) "For surjectivity, $(a, b) = (2u - v,\\ v - u)$."
    use (2 * u - v, v - u)
    simp only [Prod.mk.injEq]
    constructor
    · ring
    · ring

/-!
# On paper
Injective: if $(a + b, a + 2b) = (c + d, c + 2d)$, subtracting the first coordinates from the
second gives $b = d$, and then $a = c$.

Surjective: given $(u, v)$, take $a = 2u - v$ and $b = v - u$, both integers. Then
$a + b = u$ and $a + 2b = 2u - v + 2v - 2u = v$.
-/
