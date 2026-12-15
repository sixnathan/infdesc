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
id: tutorial.boss
title: "Sharing an assumption"
---

# Intro

Everything from this world, in one proof. Three arrows to assume, a hypothesis that needs two
inputs, and one input you have to build with a function.

Read the goal carefully: brackets group the first two parts, so they are hypotheses to assume,
not things to prove. Check the panel after every step.
-/


/-- If $P \Rightarrow (Q \Rightarrow R)$ and $P \Rightarrow Q$, then $P \Rightarrow R$. -/
theorem tutorial_sharing_assumption (P Q R : Prop) : (P → Q → R) → (P → Q) → P → R := by
  hint "How many assumptions does the goal offer?"
  hint (hidden := true) "Three: `P → Q → R`, `P → Q` and `P`. Name them all at once."
  hint (hidden := true) "Try `intro hpqr hpq hp`."
  intro hpqr hpq hp
  hint "Which hypothesis ends in `R`?"
  hint (hidden := true) "`{hpqr}` ends in `R` and needs `P` and `Q`."
  hint (hidden := true) "Try `apply {hpqr}`."
  apply hpqr
  hint "The first goal is `P`."
  hint (hidden := true) "Try `exact {hp}`."
  exact hp
  hint "The goal `Q` is not a hypothesis. Which function produces it?"
  hint (hidden := true) "`{hpq}` turns `{hp}` into a proof of `Q`."
  hint (hidden := true) "Try `exact {hpq} {hp}`."
  exact hpq hp

/-!
# Conclusion

You can now read a statement, follow the goal panel, use implications forwards with `exact` and
backwards with `apply`, and prove them with `intro`. The next world adds "and", "or" and "not".

# On paper

Assume $P \Rightarrow (Q \Rightarrow R)$, $P \Rightarrow Q$ and $P$. We must show $R$. From $P$
and $P \Rightarrow Q$ we get $Q$. Then from $P$, $Q$ and $P \Rightarrow (Q \Rightarrow R)$ we get
$R$.
-/
