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
id: gym-var-1.dividing-both-sides
title: "Senders and receivers"
difficulty: 3
tags: images fixed-points sets
family: The smallest closed set
needs: functions
---
-/

/-- Let $f : X \to Y$ and $g : Y \to X$ be any functions. Then there is a set $A \subseteq X$ such that $g$ maps the complement of $f(A)$ in $Y$ exactly onto the complement of $A$ in $X$: $g(Y \setminus f(A)) = X \setminus A$. -/
theorem gym_var1_senders {X Y : Type} (f : X → Y) (g : Y → X) :
    ∃ A : Set X, g '' (f '' A)ᶜ = Aᶜ := by
  hint (hidden := true) "Rewrite the equation so that $A$ stands alone on one side. What kind of equation is it?"
  hint (hidden := true) "$A = \\Phi(A)$ with $\\Phi(S) = X \\setminus g(Y \\setminus f(S))$. What does $\\Phi$ do to an inclusion $S \\subseteq T$? Count the complements."
  hint (hidden := true) "$\\Phi$ preserves inclusions, so the intersection $L$ of all $S$ with $\\Phi(S) \\subseteq S$ satisfies $\\Phi(L) = L$. Prove that again, for this $\\Phi$."
  hint (hidden := true) "Try `have mono : ∀ S T : Set X, S ⊆ T → (g '' (f '' S)ᶜ)ᶜ ⊆ (g '' (f '' T)ᶜ)ᶜ := by ...`."
  have mono : ∀ S T : Set X, S ⊆ T → (g '' (f '' S)ᶜ)ᶜ ⊆ (g '' (f '' T)ᶜ)ᶜ := by
    intro S T hST x hx hxT
    apply hx
    obtain ⟨y, hy, hyx⟩ := hxT
    use y
    constructor
    · rintro ⟨s, hs, hsy⟩
      apply hy
      exact ⟨s, hST hs, hsy⟩
    · exact hyx
  have fixed : ∀ Φ : Set X → Set X, (∀ S T, S ⊆ T → Φ S ⊆ Φ T) → ∃ L, Φ L = L := by
    intro Φ hΦ
    have closed : Φ {x | ∀ S, Φ S ⊆ S → x ∈ S} ⊆ {x | ∀ S, Φ S ⊆ S → x ∈ S} := by
      intro x hx S hS
      apply hS
      have hLS : {x | ∀ S, Φ S ⊆ S → x ∈ S} ⊆ S := by
        intro z hz
        exact hz S hS
      exact hΦ _ _ hLS hx
    use {x | ∀ S, Φ S ⊆ S → x ∈ S}
    apply Set.Subset.antisymm closed
    intro x hx
    exact hx _ (hΦ _ _ closed)
  obtain ⟨A, hA⟩ := fixed (fun S => (g '' (f '' S)ᶜ)ᶜ) mono
  use A
  have h : (g '' (f '' A)ᶜ)ᶜ = A := hA
  rw [← compl_compl (g '' (f '' A)ᶜ), h]

/-!
# Conclusion
Nothing here looks like "the smallest set", until the equation is solved for $A$. Two complements cancel, so the general theorem applies. If $f$ and $g$ are injective, use $f$ on $A$ and $g^{-1}$ elsewhere: that is the Schröder–Bernstein theorem.

# On paper
For $S \subseteq X$ let $\Phi(S) = X \setminus g(Y \setminus f(S))$. The claim is that $\Phi(A) = A$ for some $A$: taking complements, $X \setminus A = g(Y \setminus f(A))$.

*$\Phi$ preserves inclusions.* Let $S \subseteq T$. Then $f(S) \subseteq f(T)$, so $Y \setminus f(T) \subseteq Y \setminus f(S)$, so $g(Y \setminus f(T)) \subseteq g(Y \setminus f(S))$, and taking complements again, $\Phi(S) \subseteq \Phi(T)$.

*Fixed point.* Let $A$ be the intersection of all $S \subseteq X$ with $\Phi(S) \subseteq S$. For each such $S$ we have $A \subseteq S$, so $\Phi(A) \subseteq \Phi(S) \subseteq S$. Hence $\Phi(A) \subseteq A$. Applying $\Phi$ gives $\Phi(\Phi(A)) \subseteq \Phi(A)$, so $\Phi(A)$ is one of the sets $S$, and $A \subseteq \Phi(A)$. Therefore $\Phi(A) = A$.
-/
