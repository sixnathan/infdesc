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
id: gym-var-5.circles-of-friends
title: "Circles of friends"
difficulty: 2
tags: equivalence-relations
family: Only what the map can see
needs: equivalence-relations
goal_form: intro hR A
---
-/

/-- Let $R$ be an equivalence relation on $X$ and $A \subseteq X$. If $A$ contains with every element everything that is related to it, then so does the complement of $A$, and the other way round. -/
theorem var5_circles_of_friends {X : Type} (R : X → X → Prop) :
    Equivalence R → ∀ (A : Set X), ((∀ a b, R a b → a ∈ A → b ∈ A) ↔ ∀ a b, R a b → a ∉ A → b ∉ A) := by
  hint (hidden := true) "Try `intro hR A`."
  intro hR A
  hint (hidden := true) "Which of the three properties of an equivalence relation matters here?"
  hint (hidden := true) "Suppose $a \\notin A$, $R(a, b)$, and $b \\in A$. Walk back from $b$ to $a$."
  hint (hidden := true) "Try `constructor`, `intro h a b hab ha hb`, and `hR.symm hab`."
  constructor
  · intro h a b hab ha hb
    exact ha (h b a (hR.symm hab) hb)
  · intro h a b hab ha
    by_contra hb
    exact h b a (hR.symm hab) hb ha

/-!
# Conclusion
Such an $A$ is a union of equivalence classes, and so is what is left. For a relation that isn't symmetric, like $\le$, this fails.

# On paper
Let $A$ be closed under $R$. Let $a \notin A$ and $R(a, b)$. If $b \in A$, then $R(b, a)$ by symmetry, so $a \in A$, a contradiction. So $b \notin A$. The other direction is the same statement for the complement of $A$.
-/
