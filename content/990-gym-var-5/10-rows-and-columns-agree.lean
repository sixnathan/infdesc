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
id: gym-var-5.rows-and-columns-agree
title: "Rows and columns"
difficulty: 2
tags: sets
family: Only what the map can see
needs: set-operations
goal_form: intro h1 h2
---
-/

/-- Let $S \subseteq X \times Y$. Whether $(x, y) \in S$ does not depend on $y$, and it does not depend on $x$ either. Then $S = \emptyset$ or $S = X \times Y$. -/
theorem var5_rows_and_columns_agree {X Y : Type} (S : Set (X × Y)) :
    (∀ x y y', (x, y) ∈ S → (x, y') ∈ S) → (∀ x x' y, (x, y) ∈ S → (x', y) ∈ S) → S = ∅ ∨ S = Set.univ := by
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint (hidden := true) "Suppose that $S$ has one element $(a, b)$. How do you get from there to any $(x, y)$?"
  hint (hidden := true) "Change one coordinate at a time: $(a, b)$, then $(a, y)$, then $(x, y)$."
  hint (hidden := true) "Try `by_cases h : ∃ p, p ∈ S`, and in the first case `right`, `obtain ⟨⟨a, b⟩, hp⟩ := h`, `ext ⟨x, y⟩`."
  by_cases h : ∃ p, p ∈ S
  · right
    obtain ⟨⟨a, b⟩, hp⟩ := h
    ext ⟨x, y⟩
    constructor
    · intro _
      exact Set.mem_univ (x, y)
    · intro _
      exact h2 a x y (h1 a b y hp)
  · left
    ext p
    constructor
    · intro hp
      exact h ⟨p, hp⟩
    · intro hp
      exact False.elim hp

/-!
# Conclusion
$S$ is a preimage under $(x, y) \mapsto x$ and also under $(x, y) \mapsto y$. What can be seen from both sides separately is nothing at all.

# On paper
Suppose $S \neq \emptyset$, say $(a, b) \in S$. Let $(x, y)$ be any point. Since membership does not depend on the second coordinate, $(a, y) \in S$. Since it does not depend on the first, $(x, y) \in S$. So $S = X \times Y$.
-/
