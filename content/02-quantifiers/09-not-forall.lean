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
id: quantifiers.not-forall
title: Counterexamples
disabled_tactics: tauto
blocked_theorems: not_forall_of_exists_not Classical.not_forall
goal_form: intro h
---

# Intro

To show that $\forall x, P(x)$ is false, it is enough
to find one $x$ for which $P(x)$ fails.
-/

variable (α : Type) (P : α → Prop)

/-- If some $x$ satisfies $\neg P(x)$, then it is not the case that $P(x)$ for all $x$. -/
theorem quantifiers_not_forall :
    (∃ x, ¬ P x) → (¬ ∀ x, P x) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "The goal is a negation. What does that let you assume?"
  hint (hidden := true) "Assume `∀ x, P x` and aim for `False`."
  hint (hidden := true) "Try `intro hall`."
  intro hall
  hint "What does `h` give you?"
  hint (hidden := true) "Name the counterexample. Try `obtain ⟨x, hx⟩ := h`."
  obtain ⟨x, hx⟩ := h
  hint "Which of your facts contradict each other?"
  hint (hidden := true) "`hall x` and `hx` contradict each other."
  hint (hidden := true) "Try `exact hx (hall x)`."
  exact hx (hall x)

/-!
# Conclusion

The converse, from `¬ ∀ x, P x` to `∃ x, ¬ P x`, is true too, but needs proof by
contradiction. It is this world's last level.

# On paper

Assume there is some $x$ with $\neg P(x)$. To prove $\neg \forall x, P(x)$, suppose that $P(x)$ holds for all $x$. Fix an $x$ with $\neg P(x)$. The assumption, applied to this $x$, gives $P(x)$, a contradiction. Hence not every $x$ satisfies $P(x)$: the $x$ we fixed is a counterexample.
-/
