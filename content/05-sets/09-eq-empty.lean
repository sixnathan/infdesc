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
id: sets.eq-empty
title: Proving a set is empty
new_theorems: Set.eq_empty_iff_forall_notMem
blocked_theorems: Set.sep_eq_empty_iff_mem_false
---

# Intro

**Strategy (proving that a set is inhabited or empty).** To prove a set is empty, assume it has
an element and derive a contradiction. Rewriting with

```
Set.eq_empty_iff_forall_notMem : A = ∅ ↔ ∀ x, x ∉ A
```

puts `A = ∅` in that form.
-/

/-- No object has a property and also fails to have it: $\{x \mid P(x) \wedge \neg P(x)\} = \varnothing$. -/
theorem sets_eq_empty {α : Type} (P : α → Prop) : {x | P x ∧ ¬P x} = ∅ := by
  hint "Which new theorem turns the goal into a statement about elements?"
  hint (hidden := true) "Try `rw [Set.eq_empty_iff_forall_notMem]`."
  rw [Set.eq_empty_iff_forall_notMem]
  hint "`x ∉ A` means `x ∈ A → False`. What can you introduce?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What does `hx` say? Unfold it."
  hint (hidden := true) "Try `rw [Set.mem_ofPred_eq] at hx`."
  rw [Set.mem_ofPred_eq] at hx
  hint "`hx` is a conjunction. Take it apart."
  hint (hidden := true) "Try `obtain ⟨hP, hnP⟩ := hx`."
  obtain ⟨hP, hnP⟩ := hx
  hint "Which two hypotheses contradict each other?"
  hint (hidden := true) "Try `exact hnP hP`."
  exact hnP hP

/-!
# On paper
To show the set is empty, suppose $x$ is an element of it and derive a contradiction. By definition of the set, $P(x)$ and $\neg P(x)$ both hold. These contradict each other. Hence the set has no elements, so it equals $\varnothing$.
-/
