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
---

# Intro

One of the logical axioms in the book says that a contradiction implies *every* statement:
from `⊥` we may conclude anything. (This is sometimes called the *principle of explosion*.)

In Lean, `exfalso` changes any goal into `False`. That is useful when your hypotheses
contradict each other: prove `False` from them, and the original goal follows.
-/

/-- If $p$ and $\neg p$ are both true, then any $q$ is true. -/
theorem propositional_exfalso (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  hint "Nothing you have mentions `q`. Look at the hypotheses instead: what is odd about them?"
  hint (hidden := true) "Your hypotheses contradict each other, so it is enough to prove `False`."
  hint (hidden := true) "Try `exfalso`."
  exfalso
  hint "How do `hp` and `hnp` combine to give `False`?"
  hint (hidden := true) "Try `exact hnp hp`."
  exact hnp hp

/-!
# Conclusion

`exfalso` throws away the goal, so only use it when you can really derive `False`.
-/
