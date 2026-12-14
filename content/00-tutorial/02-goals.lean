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
id: tutorial.goals
title: Reading the goal panel
---

# Intro

The *Goals* panel shows where your proof stands:

```
A B C : Prop
ha : A
hb : B
⊢ C
```

Each line above `⊢` is something you have: a name, a colon, and what it says. The first line
introduces three statements at once. Below `⊢` (read "show") is the goal.

Every tactic changes this panel, and the proof is finished when no goal is left. Writing a proof
in Lean means looking at the panel, choosing a tactic, and looking again.

Here the statements have names in words. Read the panel and pick the hypothesis you need.
-/


/-- If it is sunny, it is warm and it is windy, then it is warm. -/
theorem tutorial_goals (Sunny Warm Windy : Prop) (hs : Sunny) (hw : Warm) (hwi : Windy) :
    Warm := by
  hint "Three hypotheses sit above `⊢`. Which one matches the goal?"
  hint (hidden := true) "The goal is `Warm`, and `hw : Warm`."
  hint (hidden := true) "Try `exact hw`."
  exact hw

/-!
# Conclusion

Two hypotheses went unused. A hypothesis you may use is not one you must use.

# On paper

By hypothesis it is warm, which is what we had to show.
-/
