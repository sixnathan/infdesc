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
id: sets.subset-setof
title: Weakening the condition
blocked_theorems: Set.sep_subset
---

# Intro

Sets given by properties compare through their properties: anything with `P x ∧ Q x` has
`P x`. One `rw` can work on a hypothesis and the goal together:

```
rw [lemma] at hy ⊢   -- rewrite in hy and in the goal
```

Type `\|-` for ⊢.
-/

/-- $\{x \mid P(x) \wedge Q(x)\} \subseteq \{x \mid P(x)\}$. -/
theorem sets_subset_setOf {α : Type} (P Q : α → Prop) : {x | P x ∧ Q x} ⊆ {x | P x} := by
  hint "How do you start a subset proof?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What do the memberships in `hx` and the goal mean?"
  hint (hidden := true) "Unfold both with one `rw`."
  hint (hidden := true) "Try `rw [Set.mem_ofPred_eq] at hx ⊢`."
  rw [Set.mem_ofPred_eq] at hx ⊢
  hint "`hx` is a conjunction. Which part do you need?"
  hint (hidden := true) "Try `obtain ⟨hP, hQ⟩ := hx`."
  obtain ⟨hP, hQ⟩ := hx
  hint "The goal is one of your hypotheses."
  hint (hidden := true) "Try `exact hP`."
  exact hP

/-!
# On paper
Let $x \in \{x \mid P(x) \wedge Q(x)\}$. By definition of the set, $P(x)$ and $Q(x)$ both hold. In particular $P(x)$ holds, so $x \in \{x \mid P(x)\}$. Hence $\{x \mid P(x) \wedge Q(x)\} \subseteq \{x \mid P(x)\}$.
-/
