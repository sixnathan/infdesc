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
---

# Intro

`exact` works forwards: you assemble a proof from what you have. `apply` works backwards, from
the goal. With `h : A → B` and the goal `B`,

```
apply h
```

changes the goal to `A`: to show `B`, it is enough to show `A`.

Working backwards is often easier: you only need to ask which hypothesis *ends* in the goal.
-/


/-- If $P$ and $P \Rightarrow Q$ hold, then $Q$ holds. -/
theorem tutorial_apply (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  hint "Which hypothesis has the goal `Q` as its conclusion?"
  hint (hidden := true) "`hpq` ends in `Q`. Applying it leaves `P` to prove."
  hint (hidden := true) "Try `apply hpq`."
  apply hpq
  hint "The goal is now `P`. What proves it?"
  hint (hidden := true) "Try `exact hp`."
  exact hp

/-!
# Conclusion

This is the implication level again. `exact hpq hp` and the pair `apply hpq`, `exact hp` are the
same proof, read in opposite directions.

# On paper

To show $Q$, it suffices, since $P \Rightarrow Q$, to show $P$. And $P$ holds by hypothesis.
-/
