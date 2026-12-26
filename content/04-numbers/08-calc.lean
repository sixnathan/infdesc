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
id: numbers.calc
title: Step by step
new_tactics: calc
disabled_tactics: linarith nlinarith
goal_form: intro h
---

# Intro

A written calculation is a chain, `A = B = C`, each step with its own reason. `calc` writes
one, with a proof after each step. Given `h : x * y = 5`:

```
calc x * (y + 1) = x * y + x := by ring
  _ = 5 + x := by rw [h]
```

`_` stands for the previous right-hand side. Steps may mix `=`, `≤` and `<`.
-/

/-- If $a - b = 3$, then $a^2 - b^2 = 3(a + b)$. -/
theorem numbers_calc (a b : ℤ) :
    a - b = 3 → a ^ 2 - b ^ 2 = 3 * (a + b) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Neither `ring` nor `rw [h]` works alone. How could `a - b` appear?"
  hint (hidden := true) "Factorise `a ^ 2 - b ^ 2` by `ring`, then use `h`."
  hint (hidden := true) "Try `calc a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring`, then on a new line `_ = 3 * (a + b) := by rw [h]`."
  calc a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    _ = 3 * (a + b) := by rw [h]

/-!
# On paper
Suppose $a - b = 3$. Factorising a difference of squares and then substituting,
$$a^2 - b^2 = (a - b)(a + b) = 3(a + b).$$
-/
