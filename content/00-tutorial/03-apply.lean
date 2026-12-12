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
id: tutorial.apply
title: Working backwards
new_tactics: apply
boss: true
---

# Intro

Given `h : Q → R`, to prove `R` it is enough to prove `Q`.

```
apply h
```

turns the goal `R` into `Q`. Working backwards from the goal is often easier than working
forwards from the hypotheses.
-/


/-- Implication is transitive: `P → Q` and `Q → R` give `P → R`. -/
theorem tutorial_apply (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  hint "What does the shape of the goal suggest you do first?"
  hint (hidden := true) "The goal is an implication. Try `intro hp`."
  intro hp
  hint "Which hypothesis has `R` as its conclusion?"
  hint (hidden := true) "`hqr` reduces `R` to `Q`. Try `apply hqr`."
  apply hqr
  hint "Now `Q` is the goal. Which hypothesis ends in `Q`?"
  hint (hidden := true) "Try `apply hpq`, then `exact {hp}`."
  apply hpq
  hint (hidden := true) "`{hp}` proves `P`. Try `exact {hp}`."
  exact hp

/-!
# Conclusion

With `exact`, `intro` and `apply` you can already prove any statement built from implications
alone.
-/
