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
id: gym-book-4.sandwiched-set
title: "A set squeezed between equinumerous sets"
difficulty: 1
tags: cardinality
needs: cardinality
goal_form: intro hXZ hXY hYZ
---
-/

open Cardinal

/-- Let $X \subseteq Y \subseteq Z$ with $|X| = |Z|$. Then $|X| = |Y| = |Z|$. (Book, Exercise 10.1.23) -/
theorem book4_sandwiched_set {α : Type} (X Y Z : Set α) :
    #X = #Z → X ⊆ Y → Y ⊆ Z → #X = #Y ∧ #Y = #Z := by
  hint (hidden := true) "Try `intro hXZ hXY hYZ`."
  intro hXZ hXY hYZ
  hint (hidden := true) "Inclusions give $|X| \\le |Y| \\le |Z|$; with $|X| = |Z|$, antisymmetry (Cantor–Schröder–Bernstein) closes both equalities."
  hint (hidden := true) "`mk_le_mk_of_subset : s ⊆ t → #s ≤ #t` and `le_antisymm`."
  hint (hidden := true) "Try `have h1 : #X ≤ #Y := mk_le_mk_of_subset hXY`."
  have h1 : #X ≤ #Y := mk_le_mk_of_subset hXY
  have h2 : #Y ≤ #Z := mk_le_mk_of_subset hYZ
  constructor
  · apply le_antisymm h1
    rw [hXZ]
    exact h2
  · apply le_antisymm h2
    rw [← hXZ]
    exact h1

/-!
# On paper
The inclusion maps $X \to Y$ and $Y \to Z$ are injections, so $|X| \le |Y| \le |Z|$. Since $|Z| = |X|$, we get $|Y| \le |Z| = |X|$ and $|X| \le |Y|$, so $|X| = |Y|$ by the Cantor–Schröder–Bernstein theorem. Similarly $|Z| = |X| \le |Y|$ and $|Y| \le |Z|$ give $|Y| = |Z|$.
-/
