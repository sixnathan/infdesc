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
id: gym-images.the-other-side
title: "The other side"
difficulty: 3
tags: functions images bijective
blocked_theorems: Set.image_compl_eq Set.image_compl_eq_range_diff_image Set.image_compl_subset Set.subset_image_compl
needs: injections
---
-/

/-- Let $f : X \to Y$. Then $f[X \setminus A] = Y \setminus f[A]$ holds for all $A \subseteq X$ if and only if $f$ is bijective. -/
theorem gym_images_the_other_side {X Y : Type} (f : X → Y) :
    (∀ A : Set X, f '' Aᶜ = (f '' A)ᶜ) ↔ Function.Bijective f := by
  hint (hidden := true) "Two inclusions on the left, two properties on the right. Which inclusion gives which property, and for which $A$?"
  hint (hidden := true) "For surjectivity take $A = \\emptyset$. For injectivity take $A = \\{b\\}$."
  hint (hidden := true) "Try `constructor`, `intro h`, `constructor`. Then for injectivity: `intro a b hab`, `by_contra hne`, `have ha : f a ∈ f '' {b}ᶜ := ⟨a, hne, rfl⟩`."
  constructor
  · intro h
    constructor
    · intro a b hab
      by_contra hne
      have ha : f a ∈ f '' {b}ᶜ := ⟨a, hne, rfl⟩
      rw [h] at ha
      exact ha ⟨b, rfl, hab.symm⟩
    · intro y
      have hy : y ∈ (f '' ∅)ᶜ := by
        rintro ⟨x, hx, -⟩
        exact hx
      rw [← h] at hy
      obtain ⟨x, -, hx⟩ := hy
      exact ⟨x, hx⟩
  · rintro ⟨inj, surj⟩ A
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨a, ha, hax⟩
      apply hx
      rw [← inj hax]
      exact ha
    · intro hy
      obtain ⟨x, rfl⟩ := surj y
      exact ⟨x, fun hx ↦ hy ⟨x, hx, rfl⟩, rfl⟩

/-!
# Conclusion
The inclusion $\subseteq$ for all $A$ is injectivity, and $\supseteq$ for all $A$ is surjectivity.

# On paper
($\Rightarrow$) *Injective:* let $f(a) = f(b)$ and suppose $a \neq b$. Then $a \in X \setminus \{b\}$, so $f(a) \in Y \setminus f[\{b\}]$. But $f(a) = f(b)$, a contradiction. *Surjective:* for $A = \emptyset$ the law says $f[X] = Y$.

($\Leftarrow$) ($\subseteq$) Let $x \notin A$. If $f(x) = f(a)$ with $a \in A$, then $x = a \in A$, a contradiction; so $f(x) \notin f[A]$.

($\supseteq$) Let $y \notin f[A]$ and $y = f(x)$. Then $x \notin A$, so $y \in f[X \setminus A]$.
-/
