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
---

# Intro

If every object with property `P` also has property `Q`, then the set of `P`-things sits inside
the set of `Q`-things. This is the bridge between the logic of Chapter 1 and the sets of
Chapter 2: implication between properties is containment between sets.
-/

/-- If $P(x) \Rightarrow Q(x)$ for all $x$, then $\{x \mid P(x)\} \subseteq \{x \mid Q(x)\}$. -/
theorem sets_subset_of_imp {α : Type} (P Q : α → Prop) (h : ∀ x, P x → Q x) :
    {x | P x} ⊆ {x | Q x} := by
  hint "Take an element of the left-hand set."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What do the memberships in `hx` and in the goal mean?"
  hint (hidden := true) "Unfold both memberships with `rw [Set.mem_ofPred_eq] at hx ⊢`."
  rw [Set.mem_ofPred_eq] at hx ⊢
  hint "Which hypothesis turns `P x` into `Q x`?"
  hint (hidden := true) "`h x` is a proof of `P x → Q x`. Try `exact h x hx`."
  exact h x hx

/-!
# Conclusion

The converse holds too: a containment between set-builder sets gives back the implication.
-/
