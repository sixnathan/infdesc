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
id: tutorial.intro
title: Assume, then show
new_tactics: intro
---

# Intro

So far implications were hypotheses, to be used. Now one is the goal, to be proved. To prove
"if `A` then `B`", assume `A` and show `B`.

```
intro ha
```

does exactly that. The panel

```
⊢ A → B
```

becomes

```
ha : A
⊢ B
```

The assumption moves above the line, under the name you chose.
-/


/-- If $Q$ holds, then $P \Rightarrow Q$ holds, whatever $P$ is. -/
theorem tutorial_intro (P Q : Prop) (hq : Q) : P → Q := by
  hint "The goal is an implication. How do you start proving one?"
  hint (hidden := true) "Assume `P`: `intro` moves it above the line."
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "The goal `Q` does not need `{hp}`. Which hypothesis proves it?"
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

`intro` is the "suppose that…" of a written proof. Here the assumption went unused: a true
statement is implied by anything.

# On paper

Suppose $P$. We must show $Q$, and $Q$ holds by hypothesis. Hence $P \Rightarrow Q$.
-/
