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
id: gym-var-1.a-set-that-stays
title: "A set that stays where it is"
difficulty: 3
tags: sets fixed-points general
family: The smallest closed set
needs: sets
---
-/

/-- Let $\Phi : \mathcal{P}(X) \to \mathcal{P}(X)$ satisfy: if $S \subseteq T$, then $\Phi(S) \subseteq \Phi(T)$. Then there is a set $L \subseteq X$ with $\Phi(L) = L$ which is contained in every set $S \subseteq X$ with $\Phi(S) \subseteq S$. -/
theorem gym_var1_set_that_stays {X : Type} (Φ : Set X → Set X)
    (hΦ : ∀ S T, S ⊆ T → Φ S ⊆ Φ T) :
    ∃ L, Φ L = L ∧ ∀ S, Φ S ⊆ S → L ⊆ S := by
  hint (hidden := true) "The second condition leaves little freedom: $L$ lies inside every $S$ with $\\Phi(S) \\subseteq S$. What is the largest set which does?"
  hint (hidden := true) "Let $L$ be the intersection of all $S$ with $\\Phi(S) \\subseteq S$. First prove $\\Phi(L) \\subseteq L$."
  hint (hidden := true) "For $L \\subseteq \\Phi(L)$ you need only that $\\Phi(L)$ is one of the sets in the intersection. Apply $\\Phi$ to $\\Phi(L) \\subseteq L$."
  hint (hidden := true) "Try `have below : ∀ S, Φ S ⊆ S → {x | ∀ S, Φ S ⊆ S → x ∈ S} ⊆ S := by ...`."
  have below : ∀ S, Φ S ⊆ S → {x | ∀ S, Φ S ⊆ S → x ∈ S} ⊆ S := by
    intro S hS x hx
    exact hx S hS
  have closed : Φ {x | ∀ S, Φ S ⊆ S → x ∈ S} ⊆ {x | ∀ S, Φ S ⊆ S → x ∈ S} := by
    intro x hx S hS
    apply hS
    exact hΦ _ _ (below S hS) hx
  use {x | ∀ S, Φ S ⊆ S → x ∈ S}
  constructor
  · apply Set.Subset.antisymm
    · exact closed
    · apply below
      apply hΦ
      exact closed
  · exact below

/-!
# Conclusion
The general theorem (Knaster and Tarski). "Closed under some rules" is now $\Phi(S) \subseteq S$, where $\Phi(S)$ is what the rules make from $S$. The equation $\Phi(L) = L$ is new: every element of the smallest closed set was made by a rule.

# On paper
Call $S \subseteq X$ *closed* if $\Phi(S) \subseteq S$, and let $L$ be the intersection of all closed sets. By definition $L \subseteq S$ for every closed $S$, which is the second claim.

*$\Phi(L) \subseteq L$.* Let $S$ be closed. Then $L \subseteq S$, so $\Phi(L) \subseteq \Phi(S) \subseteq S$. So $\Phi(L)$ is contained in every closed set, and hence in their intersection $L$.

*$L \subseteq \Phi(L)$.* Apply $\Phi$ to the inclusion $\Phi(L) \subseteq L$ just proved: $\Phi(\Phi(L)) \subseteq \Phi(L)$. So $\Phi(L)$ is a closed set, and therefore contains $L$.

Together $\Phi(L) = L$.
-/
