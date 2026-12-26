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
id: gym-book-3.four-set-inclusion-exclusion
title: "Inclusion–exclusion for four sets"
difficulty: 3
tags: inclusion-exclusion combinatorics
needs: alternating-sums
---
-/

open Finset

/-- For finite sets $W, X, Y, Z$: $|W \cup X \cup Y \cup Z|$ is the sum of the four sizes, minus the six pairwise intersections, plus the four triple intersections, minus $|W \cap X \cap Y \cap Z|$. (Book, Exercise 8.2.31) -/
theorem book3_four_set_inclusion_exclusion {α : Type} [DecidableEq α] (W X Y Z : Finset α) :
    ((W ∪ X ∪ Y ∪ Z).card : ℤ) = W.card + X.card + Y.card + Z.card
      - (W ∩ X).card - (W ∩ Y).card - (W ∩ Z).card - (X ∩ Y).card - (X ∩ Z).card - (Y ∩ Z).card
      + (W ∩ X ∩ Y).card + (W ∩ X ∩ Z).card + (W ∩ Y ∩ Z).card + (X ∩ Y ∩ Z).card
      - (W ∩ X ∩ Y ∩ Z).card := by
  hint (hidden := true) "Prove the two- and three-set formulas first. Then $|A \\cup Z| = |A| + |Z| - |A \\cap Z|$ with $A = W \\cup X \\cup Y$, and $A \\cap Z = (W \\cap Z) \\cup (X \\cap Z) \\cup (Y \\cap Z)$ is a union of three sets."
  hint (hidden := true) "`Finset.card_union_add_card_inter` gives the two-set formula; `Finset.union_inter_distrib_right` distributes; identities like `W ∩ Z ∩ (X ∩ Z) = W ∩ X ∩ Z` follow from `ext x; simp only [Finset.mem_inter]; tauto`."
  hint (hidden := true) "Try `have two : ∀ A B : Finset α, ((A ∪ B).card : ℤ) = A.card + B.card - (A ∩ B).card := by`."
  have two : ∀ A B : Finset α, ((A ∪ B).card : ℤ) = A.card + B.card - (A ∩ B).card := by
    intro A B
    have := Finset.card_union_add_card_inter A B
    omega
  have three : ∀ A B C : Finset α, ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card
      - (A ∩ B).card - (A ∩ C).card - (B ∩ C).card + (A ∩ B ∩ C).card := by
    intro A B C
    rw [two (A ∪ B) C, two A B, Finset.union_inter_distrib_right, two (A ∩ C) (B ∩ C)]
    have : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [this]
    ring
  rw [two (W ∪ X ∪ Y) Z, three W X Y, Finset.union_inter_distrib_right,
    Finset.union_inter_distrib_right, three (W ∩ Z) (X ∩ Z) (Y ∩ Z)]
  have e1 : W ∩ Z ∩ (X ∩ Z) = W ∩ X ∩ Z := by ext x; simp only [Finset.mem_inter]; tauto
  have e2 : W ∩ Z ∩ (Y ∩ Z) = W ∩ Y ∩ Z := by ext x; simp only [Finset.mem_inter]; tauto
  have e3 : X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by ext x; simp only [Finset.mem_inter]; tauto
  have e4 : W ∩ Z ∩ (X ∩ Z) ∩ (Y ∩ Z) = W ∩ X ∩ Y ∩ Z := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [e4, e1, e2, e3]
  ring

/-!
# On paper
From $|A \cup B| = |A| + |B| - |A \cap B|$, applied to $A \cup B$ and $C$ and using $(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$, we get
the three-set formula. Now let $A = W \cup X \cup Y$. Then $|A \cup Z| = |A| + |Z| - |A \cap Z|$, where $|A|$ is given by the
three-set formula and $A \cap Z = (W \cap Z) \cup (X \cap Z) \cup (Y \cap Z)$. Applying the three-set formula to these, and noting
$(W \cap Z) \cap (X \cap Z) = W \cap X \cap Z$ and so on, and collecting terms gives the stated formula.
-/
