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
id: gym-book-1.unique-singleton
title: "The unique singleton"
difficulty: 2
tags: sets quantifiers uniqueness
needs: sets
---
-/

/-- Let $X$ be a set. Then $\forall a \in X, \exists! U \in \mathcal{P}(X), (a \in U \wedge \exists! x \in X, x \in U)$. (Book, Exercise 3.E.2) -/
theorem book1_unique_singleton {X : Type} : ∀ a : X, ∃! U : Set X, a ∈ U ∧ ∃! x, x ∈ U := by
  hint (hidden := true) "$U = \\{a\\}$. If $U$ contains $a$ and exactly one element, every $y \\in U$ equals that element, and so does $a$."
  hint (hidden := true) "`y ∈ ({a} : Set X)` is by definition `y = a`, so `show y = a` helps."
  hint (hidden := true) "Try `intro a`, then `refine ⟨{a}, ⟨rfl, a, rfl, fun x hx ↦ hx⟩, ?_⟩`."
  intro a
  refine ⟨{a}, ⟨rfl, a, rfl, fun x hx ↦ hx⟩, ?_⟩
  rintro U ⟨haU, x, hxU, hu⟩
  ext y
  constructor
  · intro hy
    show y = a
    rw [hu y hy, hu a haU]
  · intro hy
    have hy' : y = a := hy
    rw [hy']
    exact haU

/-!
# On paper
Existence: $\{a\} \subseteq X$ contains $a$, and $a$ is its only element.

Uniqueness: let $U \subseteq X$ contain $a$ and exactly one element $x$. Then $a = x$, and every $y \in U$ equals $x = a$; so $U \subseteq \{a\}$, and $\{a\} \subseteq U$ as $a \in U$. Thus $U = \{a\}$.

The formula describes the function $X \to \mathcal{P}(X)$, $a \mapsto \{a\}$.
-/
