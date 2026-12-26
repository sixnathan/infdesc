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
id: gym-book-3.proper-subset-smaller
title: "Proper subsets are smaller"
difficulty: 2
tags: finite-sets
needs: finite-sets
blocked_theorems: Finset.card_lt_card Finset.eq_of_subset_of_card_le Finset.card_strictMono
goal_form: intro hsub hne
---
-/

/-- For a finite set $X$, no proper subset $U$ of $X$ (that is, $U \subseteq X$ and $U \neq X$) has $|U| = |X|$. (Book, Exercise 8.E.27) -/
theorem book3_proper_subset_smaller {α : Type} [DecidableEq α] (X U : Finset α) :
    U ⊆ X → U ≠ X → U.card ≠ X.card := by
  hint (hidden := true) "Try `intro hsub hne`."
  intro hsub hne
  hint (hidden := true) "Since $U \\neq X$, some $a \\in X$ is not in $U$: otherwise $U = X$ by `ext`."
  hint (hidden := true) "Then `insert a U ⊆ X`, and `Finset.card_insert_of_notMem` with `Finset.card_le_card` gives $|U| + 1 \\leq |X|$."
  hint (hidden := true) "Try `have ha : ∃ a ∈ X, a ∉ U := by`."
  have ha : ∃ a ∈ X, a ∉ U := by
    by_contra H
    push Not at H
    apply hne
    ext x
    constructor
    · intro hx
      exact hsub hx
    · intro hx
      exact H x hx
  obtain ⟨a, haX, haU⟩ := ha
  have h1 : insert a U ⊆ X := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact haX
    · exact hsub hx
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem haU] at h2
  omega

/-!
# On paper
Since $U \subseteq X$ and $U \neq X$, there is $a \in X \setminus U$. Then $U \cup \{a\} \subseteq X$, so $|U| + 1 = |U \cup \{a\}| \leq |X|$, and
$|U| < |X|$. So no proper subset of a finite set has the same size.
-/
