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
id: set-operations.compl
title: Complements
new_theorems: Set.mem_compl_iff
new_definitions: Set.compl
disabled_tactics: simp tauto
blocked_theorems: compl_compl
---

# Intro

**Definition.** Fix a universe $U$; in Lean it is every object of the type. The *complement*
$A^c$ is the set of elements of $U$ not in $A$: $A^c = U \setminus A$, so
$x \in A^c \iff x \notin A$. For example, in $U = \mathbb{N}$ the complement of the even numbers
is the odd numbers. The complement depends on $U$. In Lean `Aᶜ` is `Set.univ \ A`, and:

```
Set.mem_compl_iff A x : x ∈ Aᶜ ↔ x ∉ A
```

Type `\^c` for ᶜ.
-/

/-- $(A^c)^c = A$. -/
theorem setops_compl_compl {α : Type} (A : Set α) : Aᶜᶜ = A := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Unfold both complements."
  hint (hidden := true) "Try `rw [Set.mem_compl_iff, Set.mem_compl_iff]`."
  rw [Set.mem_compl_iff, Set.mem_compl_iff]
  hint "Two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "From `¬(x ∉ A)` to `x ∈ A`. What if no direct proof works?"
    hint (hidden := true) "Introduce the hypothesis, then assume the opposite of the goal."
    hint (hidden := true) "Try `intro h`, then `by_contra hn`."
    intro h
    by_contra hn
    hint "Two hypotheses contradict each other."
    hint (hidden := true) "Try `exact h hn`."
    exact h hn
  · hint "`x ∉ A` means `x ∈ A → False`. What can you introduce?"
    hint (hidden := true) "Try `intro h hn`."
    intro h hn
    hint "Two hypotheses contradict each other."
    hint (hidden := true) "Try `exact hn h`."
    exact hn h

/-!
# Conclusion

Complementing twice is double negation, `¬¬p ↔ p`, which needs proof by contradiction.

# On paper
We show that $x \in (A^c)^c \Leftrightarrow x \in A$ for every $x$. By definition, $x \in (A^c)^c$ means $\neg(x \notin A)$. ($\Leftarrow$) If $x \in A$, then $x \notin A$ is false, so $\neg(x \notin A)$. ($\Rightarrow$) Suppose $\neg(x \notin A)$, and suppose for contradiction that $x \notin A$. That contradicts the assumption, so $x \in A$. Hence $(A^c)^c = A$.
-/
