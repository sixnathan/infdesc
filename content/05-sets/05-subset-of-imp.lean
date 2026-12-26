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
id: sets.subset-of-imp
title: Subsets from implications
disabled_tactics: tauto
goal_form: intro h
---

# Intro

Implication between properties is containment between sets. This is the bridge from the logic
of Chapter 1 to the sets of Chapter 2.
-/

/-- If $P(x) \Rightarrow Q(x)$ for all $x$, then $\{x \mid P(x)\} \subseteq \{x \mid Q(x)\}$. -/
theorem sets_subset_of_imp {α : Type} (P Q : α → Prop) :
    (∀ x, P x → Q x) → {x | P x} ⊆ {x | Q x} := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Take an element of the left-hand set."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What do the memberships in `hx` and the goal mean?"
  hint (hidden := true) "Try `rw [Set.mem_ofPred_eq] at hx ⊢`."
  rw [Set.mem_ofPred_eq] at hx ⊢
  hint "Which hypothesis turns `P x` into `Q x`?"
  hint (hidden := true) "Try `exact h x hx`."
  exact h x hx

/-!
# Conclusion

The converse holds too: containment gives back the implication.

# On paper
Suppose $P(x) \Rightarrow Q(x)$ for all $x$. Let $x \in \{x \mid P(x)\}$, so $P(x)$ holds. By the hypothesis applied to this $x$, $Q(x)$ holds, so $x \in \{x \mid Q(x)\}$. Hence $\{x \mid P(x)\} \subseteq \{x \mid Q(x)\}$.
-/
