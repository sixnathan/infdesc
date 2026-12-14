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
id: tutorial.function
title: Implications are functions
---

# Intro

`A → B` reads "if `A` then `B`", or "`A` implies `B`". A proof of `A → B` works like a function
from algebra: give it a proof of `A`, and out comes a proof of `B`.

Lean writes a function applied to an input without brackets: $f(x)$ is `f x`. So if
`h : A → B` and `ha : A`, then `h ha` is a proof of `B`, and

```
exact h ha
```

closes the goal `B`.
-/


/-- If it rains, and rain makes the street wet, then the street is wet. -/
theorem tutorial_function (Rain Wet : Prop) (hr : Rain) (hrw : Rain → Wet) : Wet := by
  hint "No hypothesis is exactly `Wet`. Which one ends in `Wet`, and what does it need?"
  hint (hidden := true) "`hrw` turns a proof of `Rain` into a proof of `Wet`, and `hr` proves `Rain`."
  hint (hidden := true) "Try `exact hrw hr`."
  exact hrw hr

/-!
# Conclusion

The function comes first, then its input: `hr hrw` would mean "apply `hr` to `hrw`", and `hr`
is not a function. Using an implication this way is called *modus ponens*.

# On paper

It rains, and if it rains then the street is wet. By modus ponens, the street is wet.
-/
