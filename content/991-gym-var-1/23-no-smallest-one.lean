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
id: gym-var-1.no-smallest-one
title: "Growing is not enough"
difficulty: 3
tags: sets counterexample
family: The smallest closed set
needs: functions
---
-/

/-- The following is false: for every $\Phi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$ such that $S \subseteq \Phi(S)$ for all $S$, there is a set $L$ with $\Phi(L) \subseteq L$ which is contained in every set $S$ with $\Phi(S) \subseteq S$. -/
theorem gym_var1_no_smallest_one :
    ¬ ∀ Φ : Set ℕ → Set ℕ, (∀ S, S ⊆ Φ S) →
      ∃ L, Φ L ⊆ L ∧ ∀ S, Φ S ⊆ S → L ⊆ S := by
  hint (hidden := true) "You choose $\\Phi$, and so you choose which sets satisfy $\\Phi(S) \\subseteq S$. Which collection of sets has no smallest member?"
  hint (hidden := true) "If $\\{0\\}$ and $\\{1\\}$ both satisfy $\\Phi(S) \\subseteq S$, then $L$ must be empty. So $\\emptyset$ should not satisfy it."
  hint (hidden := true) "Let $\\Phi(S) = S$ for $S \\neq \\emptyset$ and $\\Phi(\\emptyset) = \\mathbb{N}$. In Lean: `fun S => {x | x ∈ S ∨ S = ∅}`."
  hint (hidden := true) "Try `intro H`, then `obtain ⟨L, hL, hmin⟩ := H (fun S => {x | x ∈ S ∨ S = ∅}) (by intro S x hx; left; exact hx)`."
  intro H
  obtain ⟨L, hL, hmin⟩ := H (fun S => {x | x ∈ S ∨ S = ∅}) (by intro S x hx; left; exact hx)
  have single : ∀ n : ℕ, L ⊆ {n} := by
    intro n
    apply hmin
    rintro x (hx | hx)
    · exact hx
    · exfalso
      have hn : n ∈ ({n} : Set ℕ) := rfl
      rw [hx] at hn
      exact hn
  have hempty : L = ∅ := by
    ext x
    constructor
    · intro hx
      have h0 : x = 0 := single 0 hx
      have h1 : x = 1 := single 1 hx
      omega
    · intro hx
      exfalso
      exact hx
  have h0 : 0 ∈ L := by
    apply hL
    right
    exact hempty
  rw [hempty] at h0
  exact h0

/-!
# Conclusion
The last theorem assumed that a larger $S$ gives a larger $\Phi(S)$. "$\Phi(S)$ is larger than $S$" sounds similar but says nothing about two different sets. What fails is that the intersection of closed sets is closed.

# On paper
Let $\Phi(\emptyset) = \mathbb{N}$ and $\Phi(S) = S$ for every nonempty $S \subseteq \mathbb{N}$. Then $S \subseteq \Phi(S)$ for all $S$.

Suppose $L$ were as described. The sets $\{0\}$ and $\{1\}$ are nonempty, so $\Phi(\{0\}) = \{0\}$ and $\Phi(\{1\}) = \{1\}$, and both satisfy $\Phi(S) \subseteq S$. Hence $L \subseteq \{0\}$ and $L \subseteq \{1\}$, so an element of $L$ would be equal to both $0$ and $1$. Therefore $L = \emptyset$. But then $\Phi(L) = \mathbb{N} \not\subseteq \emptyset = L$, contradicting $\Phi(L) \subseteq L$.

(As it must be, this $\Phi$ does not preserve inclusions: $\emptyset \subseteq \{0\}$, but $\mathbb{N} \not\subseteq \{0\}$.)
-/
