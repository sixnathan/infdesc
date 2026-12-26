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
id: gym-book-2.all-pairs-related
title: Relating sets when all pairs are related
difficulty: 2
tags: relations equivalence-relations
needs: equivalence-relations cardinality
---

# Intro

The answer is "sometimes"; we prove exactly when: precisely when $\sim$ relates every pair (this holds for any relation $\sim$). Nonempty subsets are `{A : Set X // A.Nonempty}`, with `A.1` the set.
-/

/-- Let $\sim$ be an equivalence relation on $X$ and define $A \approx B \iff \forall x \in A, \forall y \in B, x \sim y$ on $\mathcal{P}(X) \setminus \{\varnothing\}$. Then $\approx$ is an equivalence relation if and only if $x \sim y$ for all $x, y \in X$. (Book, Exercise 5.E.22) -/
theorem gym_book2_all_pairs_related {X : Type*} (E : X → X → Prop) :
    Equivalence (fun A B : {A : Set X // A.Nonempty} => ∀ x ∈ A.1, ∀ y ∈ B.1, E x y) ↔
      ∀ x y, E x y := by
  hint (hidden := true) "Reflexivity of $\\approx$ at $\\{x, y\\}$ forces $x \\sim y$. If all pairs are related, $\\approx$ relates all sets."
  hint (hidden := true) "`⟨{x, y}, ⟨x, by simp⟩⟩` is a nonempty set; membership in `{x, y}` is closed by `simp`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h x y
    exact h.refl ⟨{x, y}, ⟨x, by simp⟩⟩ x (by simp) y (by simp)
  · intro hall
    exact ⟨fun _ x _ y _ => hall x y, fun _ x _ y _ => hall x y, fun _ _ x _ y _ => hall x y⟩

/-!
# On paper
If $x \sim y$ for all $x, y$, then $A \approx B$ for all $A, B$, and a relation relating everything is an equivalence relation. Conversely suppose $\approx$ is an equivalence relation and let $x, y \in X$. Then $\{x, y\} \approx \{x, y\}$ by reflexivity, so in particular $x \sim y$. So $\approx$ is sometimes an equivalence relation (when $\sim$ has at most one class) and sometimes not (e.g. equality on a two-element set).
-/
