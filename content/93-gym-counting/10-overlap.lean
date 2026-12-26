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
id: gym-counting.overlap
title: Too big to be disjoint
difficulty: 2
tags: finite-sets
needs: finite-sets
goal_form: intro hA hB h
---
-/

open Finset

/-- If $A, B \subseteq U$ are finite and $|A| + |B| > |U|$, then $A \cap B \ne \varnothing$. -/
theorem gym_overlap {X : Type*} [DecidableEq X] (U A B : Finset X) :
    A ⊆ U → B ⊆ U → U.card < A.card + B.card → (A ∩ B).Nonempty := by
  hint (hidden := true) "Try `intro hA hB h`."
  intro hA hB h
  hint (hidden := true) "Inclusion–exclusion: $|A \\cup B| + |A \\cap B| = |A| + |B|$ (`Finset.card_union_add_card_inter`), and $|A \\cup B| \\le |U|$ (`Finset.card_le_card`)."
  hint (hidden := true) "A finset is nonempty iff its size is positive: `Finset.card_pos`."
  hint (hidden := true) "Try `have h1 := card_union_add_card_inter A B`."
  have h1 := card_union_add_card_inter A B
  have h2 := card_le_card (union_subset hA hB)
  rw [← card_pos]
  omega

/-!
# On paper
By inclusion–exclusion, $|A \cap B| = |A| + |B| - |A \cup B|$. Since $A \cup B \subseteq U$,
$|A \cup B| \le |U|$, so $|A \cap B| \ge |A| + |B| - |U| > 0$. A set with positively many
elements is nonempty.
-/
