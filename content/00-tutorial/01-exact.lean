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
id: tutorial.exact
title: Hello, hypothesis
new_tactics: exact
---

# Intro

Every level gives you a goal to prove. Below the line `⊢` is what you must show; above it are
the hypotheses you may use.

The tactic `exact h` finishes the proof when some hypothesis `h` says exactly what the goal
says.
-/


/-- If `P` holds, then `P` holds. -/
theorem tutorial_exact (P : Prop) (hp : P) : P := by
  hint "Is there a hypothesis that says exactly what the goal says?"
  hint (hidden := true) "The goal is `P`, and `hp : P` is a proof of exactly that. Try `exact hp`."
  exact hp

/-!
# Conclusion

`exact h` closes a goal when `h` proves precisely that goal.
-/
