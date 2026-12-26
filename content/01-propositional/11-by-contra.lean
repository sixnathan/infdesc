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
id: propositional.by-contra
title: Proof by contradiction
new_tactics: by_contra
goal_form: intro h
---

# Intro

To prove $p$, assume $\neg p$ and derive a
contradiction.

```
by_contra hn
```

adds `hn : ¬p` and changes the goal to `False`.

> Unlike proving a negation, this step relies on the *law of excluded middle*.
-/

/-- Double negation elimination: if $\neg\neg p$ then $p$. -/
theorem propositional_by_contra (p : Prop) :
    ¬¬p → p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Nothing to split, nothing ends in `p`. What strategy is left?"
  hint (hidden := true) "Assume `p` is false and look for a contradiction."
  hint (hidden := true) "Try `by_contra hnp`."
  by_contra hnp
  hint "Which hypothesis can produce `False`?"
  hint (hidden := true) "`h` turns `¬p` into `False`, and you have `hnp`."
  hint (hidden := true) "Try `exact h hnp`."
  exact h hnp

/-!
# Conclusion

With the earlier `¬¬p` level, this shows that `p` and `¬¬p` always have the same truth value.

# On paper

Assume $\neg\neg p$, and suppose for contradiction that $\neg p$. The hypothesis $\neg\neg p$ says precisely that $\neg p$ leads to a contradiction, so we have reached one. Hence $p$.
-/
