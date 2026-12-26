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
id: propositional.exfalso
title: From a contradiction, anything
new_tactics: exfalso
goal_form: intro hp hnp
---

# Intro

One of the book's logical axioms: from ⊥, conclude anything. This is the *principle of
explosion*.

```
exfalso
```

changes any goal into `False`. When your hypotheses contradict each other, prove `False` from
them and the goal follows.
-/

/-- If $p$ and $\neg p$ are both true, then any $q$ is true. -/
theorem propositional_exfalso (p q : Prop) :
    p → ¬p → q := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp hnp`."
  intro hp hnp
  hint "Nothing mentions `q`. What is odd about the hypotheses?"
  hint (hidden := true) "They contradict each other, so proving `False` is enough."
  hint (hidden := true) "Try `exfalso`."
  exfalso
  hint "How do `hp` and `hnp` combine to give `False`?"
  hint (hidden := true) "Try `exact hnp hp`."
  exact hnp hp

/-!
# Conclusion

`exfalso` throws the goal away, so use it only when you can really derive `False`. Inside a
term, `h.elim` proves any goal from `h : False`, so `(hnp hp).elim` does both steps at once.

# On paper

Assume $p$ and $\neg p$. These two hypotheses contradict each other, and from a contradiction any proposition follows, by the principle of explosion. In particular $q$ holds.
-/
