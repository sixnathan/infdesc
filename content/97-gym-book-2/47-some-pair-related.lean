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
id: gym-book-2.some-pair-related
title: Relating sets when some pair is related
difficulty: 3
tags: relations equivalence-relations
needs: equivalence-relations
goal_form: intro hE
---
-/

/-- Let $\sim$ be an equivalence relation on $X$ and define $A \approx B \iff \exists x \in A, \exists y \in B, x \sim y$ on the inhabited subsets of $X$. Then $\approx$ is reflexive, symmetric and transitive if and only if $x \sim y$ for all $x, y \in X$. (Book, Exercise 5.E.23) -/
theorem gym_book2_some_pair_related {X : Type*} (E : X → X → Prop) :
    Equivalence E → (((∀ A : Set X, A.Nonempty → ∃ x ∈ A, ∃ y ∈ A, E x y) ∧
      (∀ A B : Set X, (∃ x ∈ A, ∃ y ∈ B, E x y) → ∃ x ∈ B, ∃ y ∈ A, E x y) ∧
      (∀ A B C : Set X, (∃ x ∈ A, ∃ y ∈ B, E x y) → (∃ x ∈ B, ∃ y ∈ C, E x y) →
        ∃ x ∈ A, ∃ y ∈ C, E x y)) ↔
      ∀ x y, E x y) := by
  hint (hidden := true) "Try `intro hE`."
  intro hE
  hint (hidden := true) "Transitivity can fail through a set $B$ that meets two classes: $\\{x\\} \\approx \\{x, y\\} \\approx \\{y\\}$."
  hint (hidden := true) "Try `constructor`, then `rintro ⟨hrefl, hsymm, htrans⟩ x y` and apply `htrans {x} {x, y} {y}`."
  hint (hidden := true) "Membership in `{x}` and `{x, y}` is a job for `simp`; `hE.refl x` gives `E x x`."
  constructor
  · rintro ⟨hrefl, hsymm, htrans⟩ x y
    have h1 : ∃ u ∈ ({x} : Set X), ∃ v ∈ ({x, y} : Set X), E u v := by
      use x
      constructor
      · simp
      · use x
        constructor
        · simp
        · exact hE.refl x
    have h2 : ∃ u ∈ ({x, y} : Set X), ∃ v ∈ ({y} : Set X), E u v := by
      use y
      constructor
      · simp
      · use y
        constructor
        · simp
        · exact hE.refl y
    obtain ⟨u, hu, v, hv, huv⟩ := htrans {x} {x, y} {y} h1 h2
    simp at hu hv
    rw [hu, hv] at huv
    exact huv
  · intro hall
    constructor
    · intro A hA
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, a, ha, hall a a⟩
    · constructor
      · rintro A B ⟨a, ha, b, hb, _⟩
        exact ⟨b, hb, a, ha, hall b a⟩
      · rintro A B C ⟨a, ha, _, _, _⟩ ⟨_, _, c, hc, _⟩
        exact ⟨a, ha, c, hc, hall a c⟩

/-!
# On paper
If $\sim$ relates every pair, then $A \approx B$ for all inhabited $A, B$ (pick any $a \in A$, $b \in B$), so $\approx$ is an equivalence relation. Conversely suppose $\approx$ is one and let $x, y \in X$. Then $\{x\} \approx \{x, y\}$ (as $x \sim x$) and $\{x, y\} \approx \{y\}$ (as $y \sim y$), so $\{x\} \approx \{y\}$ by transitivity, which says $x \sim y$. So $\approx$ is an equivalence relation sometimes, but not always.
-/
