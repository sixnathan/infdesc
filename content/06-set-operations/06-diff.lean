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
id: set-operations.diff
title: Relative complement
new_theorems: Set.mem_sdiff
new_definitions: Set.diff
disabled_tactics: simp tauto
blocked_theorems: Set.sdiff_inter_self Set.diff_inter_self
---

# Intro

**Definition.** The *relative complement* $A \setminus B$, read "$A$ minus $B$", is the set of
elements of $A$ that are not in $B$: $x \in A \setminus B \iff x \in A \wedge x \notin B$. For
example $\{1, 2, 3\} \setminus \{2, 5\} = \{1, 3\}$; removing $5$ changes nothing, as it was never
in $A$. In Lean:

```
Set.mem_sdiff x : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B
```

Type `\\` or `\setminus` for `\`.
-/

/-- $(A \setminus B) \cap B = \varnothing$. -/
theorem setops_diff_inter {α : Type} (A B : Set α) : (A \ B) ∩ B = ∅ := by
  hint "How did you show a set is empty in the last world?"
  hint (hidden := true) "Rewrite with `Set.eq_empty_iff_forall_notMem`, then take an element."
  hint (hidden := true) "Try `rw [Set.eq_empty_iff_forall_notMem]`, then `intro x hx`."
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  hint "What does `hx` say? Unfold the memberships."
  hint (hidden := true) "Rewrite `hx` with `Set.mem_inter_iff` and `Set.mem_sdiff`."
  hint (hidden := true) "Try `rw [Set.mem_inter_iff, Set.mem_sdiff] at hx`."
  rw [Set.mem_inter_iff, Set.mem_sdiff] at hx
  hint "Now take `hx` apart."
  hint (hidden := true) "Nested brackets work with `obtain`."
  hint (hidden := true) "Try `obtain ⟨⟨ha, hnb⟩, hb⟩ := hx`."
  obtain ⟨⟨ha, hnb⟩, hb⟩ := hx
  hint "Two of your hypotheses contradict each other. Which?"
  hint (hidden := true) "Try `exact hnb hb`."
  exact hnb hb

/-!
# On paper
Suppose for contradiction that $(A \setminus B) \cap B$ has an element $x$. Then $x \in A \setminus B$ and $x \in B$. By definition of the relative complement, $x \in A$ and $x \notin B$. So $x \in B$ and $x \notin B$, a contradiction. Hence $(A \setminus B) \cap B = \varnothing$.
-/
