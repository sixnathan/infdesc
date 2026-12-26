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
id: gym-logic.diff-inter
title: De Morgan inside a set
difficulty: 1
tags: sets
needs: set-operations
---
-/

/-- $A \setminus (B \cap C) = (A \setminus B) \cup (A \setminus C)$. -/
theorem gym_diff_inter {X : Type} (A B C : Set X) : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  hint (hidden := true) "Show each side is contained in the other. For $\\subseteq$, split into cases on whether $x \\in B$."
  hint (hidden := true) "Try `ext x`."
  ext x
  constructor
  · rintro ⟨ha, hbc⟩
    by_cases hb : x ∈ B
    · right
      exact ⟨ha, fun hc => hbc ⟨hb, hc⟩⟩
    · left
      exact ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩)
    · exact ⟨ha, fun h => hb h.1⟩
    · exact ⟨ha, fun h => hc h.2⟩

/-!
# On paper
($\subseteq$) Let $x \in A$ with $x \notin B \cap C$. If $x \in B$, then $x \notin C$ (else
$x \in B \cap C$), so $x \in A \setminus C$. If $x \notin B$, then $x \in A \setminus B$.

($\supseteq$) If $x \in A \setminus B$, then $x \in A$, and $x \notin B \cap C$ since $x \notin B$.
The case $x \in A \setminus C$ is the same with $C$ in place of $B$.
-/
