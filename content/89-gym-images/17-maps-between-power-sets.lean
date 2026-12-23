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
id: gym-images.maps-between-power-sets
title: "Maps between power sets"
difficulty: 3
tags: functions images preimages powerset injective surjective
blocked_theorems: Set.image_injective Set.preimage_injective Function.Injective.image_injective Function.Surjective.preimage_injective
disabled_tactics: simp norm_num
---
-/

/-- Every $f : X \to Y$ gives $F : \mathcal{P}(X) \to \mathcal{P}(Y)$, $F(A) = f[A]$, and $G : \mathcal{P}(Y) \to \mathcal{P}(X)$, $G(B) = f^{-1}[B]$. Then $F$ is injective if and only if $f$ is, and $G$ is injective if and only if $f$ is surjective. -/
theorem gym_images_maps_between_power_sets {X Y : Type} (f : X → Y) :
    (Function.Injective (fun A : Set X ↦ f '' A) ↔ Function.Injective f) ∧
    (Function.Injective (fun B : Set Y ↦ f ⁻¹' B) ↔ Function.Surjective f) := by
  hint (hidden := true) "Four implications. Two of them ask you to choose sets, and the choice is small each time."
  hint (hidden := true) "$G$ injective $\\Rightarrow f$ surjective: if $y$ is not a value of $f$, then $\\{y\\}$ and $\\emptyset$ have the same preimage."
  hint (hidden := true) "$f$ injective $\\Rightarrow F$ injective: prove `key : ∀ A B : Set X, f '' A = f '' B → A ⊆ B` first and use it twice."
  hint (hidden := true) "Try `constructor`, then `constructor` again."
  constructor
  · constructor
    · intro h a b hab
      have e : f '' {a} = f '' {b} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : x = a := hx
          exact ⟨b, rfl, by rw [hx', hab]⟩
        · rintro ⟨x, hx, rfl⟩
          have hx' : x = b := hx
          exact ⟨a, rfl, by rw [hx', hab]⟩
      have hs : ({a} : Set X) = {b} := h e
      have ha : a ∈ ({a} : Set X) := rfl
      rw [hs] at ha
      exact ha
    · intro hf
      have key : ∀ A B : Set X, f '' A = f '' B → A ⊆ B := by
        intro A B e a ha
        have hy : f a ∈ f '' A := ⟨a, ha, rfl⟩
        rw [e] at hy
        obtain ⟨b, hb, hba⟩ := hy
        rw [← hf hba]
        exact hb
      intro A B e
      exact Set.Subset.antisymm (key A B e) (key B A e.symm)
  · constructor
    · intro h y
      by_contra hy
      have e : f ⁻¹' {y} = f ⁻¹' ∅ := by
        ext x
        constructor
        · intro hx
          exact hy ⟨x, hx⟩
        · intro hx
          exact False.elim hx
      have hs : ({y} : Set Y) = ∅ := h e
      have hm : y ∈ ({y} : Set Y) := rfl
      rw [hs] at hm
      exact hm
    · intro hf B C e
      have e' : f ⁻¹' B = f ⁻¹' C := e
      ext y
      obtain ⟨x, rfl⟩ := hf y
      show x ∈ f ⁻¹' B ↔ x ∈ f ⁻¹' C
      rw [e']

/-!
# Conclusion
Images copy injectivity. Preimages turn the arrow around, and with it injective into surjective.

# On paper
*$F$ injective $\Rightarrow f$ injective:* if $f(a) = f(b)$, then $F(\{a\}) = F(\{b\})$, so $\{a\} = \{b\}$. *Conversely* let $f[A] = f[B]$ and $a \in A$. Then $f(a) \in f[B]$, so $f(a) = f(b)$ with $b \in B$, and $a = b \in B$. So $A \subseteq B$, and by symmetry $A = B$. *$G$ injective $\Rightarrow f$ surjective:* if $y$ were not a value of $f$, then $f^{-1}[\{y\}] = \emptyset = f^{-1}[\emptyset]$, so $\{y\} = \emptyset$, a contradiction. *Conversely* let $f^{-1}[B] = f^{-1}[C]$ and $y \in Y$, $y = f(x)$. Then $y \in B \iff x \in f^{-1}[B] \iff x \in f^{-1}[C] \iff y \in C$.
-/
