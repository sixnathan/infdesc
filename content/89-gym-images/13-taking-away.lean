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
id: gym-images.taking-away
title: "Taking away"
difficulty: 3
tags: functions images injective
blocked_theorems: Set.image_diff Set.subset_image_diff Set.image_sdiff
needs: injections
---
-/

/-- Let $f : X \to Y$. (1) $f[A] \setminus f[B] \subseteq f[A \setminus B]$ for all $A, B \subseteq X$. (2) Equality holds for all $A, B$ if and only if $f$ is injective. -/
theorem gym_images_taking_away {X Y : Type} (f : X → Y) :
    (∀ A B : Set X, f '' A \ f '' B ⊆ f '' (A \ B)) ∧
    ((∀ A B : Set X, f '' (A \ B) = f '' A \ f '' B) ↔ Function.Injective f) := by
  hint (hidden := true) "(1) If $f(a) \\notin f[B]$, can $a$ be in $B$? (2) For ($\\Rightarrow$), suppose $f(a) = f(b)$ and choose sets."
  hint (hidden := true) "With $A = \\{a\\}$, $B = \\{b\\}$ and $f(a) = f(b)$ the right side is empty. If $a \\ne b$, the left side is not."
  hint (hidden := true) "Try `have sub : ∀ A B : Set X, f '' A \\ f '' B ⊆ f '' (A \\ B) := by …` first: both parts use it."
  have sub : ∀ A B : Set X, f '' A \ f '' B ⊆ f '' (A \ B) := by
    rintro A B y ⟨⟨a, ha, rfl⟩, hy⟩
    exact ⟨a, ⟨ha, fun hb ↦ hy ⟨a, hb, rfl⟩⟩, rfl⟩
  constructor
  · exact sub
  · constructor
    · intro h a b hab
      by_contra hne
      have ha : f a ∈ f '' ({a} \ {b}) := ⟨a, ⟨rfl, hne⟩, rfl⟩
      rw [h] at ha
      exact ha.2 ⟨b, rfl, hab.symm⟩
    · intro hf A B
      apply Set.Subset.antisymm
      · rintro y ⟨a, ⟨ha, hb⟩, rfl⟩
        constructor
        · exact ⟨a, ha, rfl⟩
        · rintro ⟨b, hbB, hba⟩
          apply hb
          rw [← hf hba]
          exact hbB
      · exact sub A B

/-!
# Conclusion
"Not in an image" is a "for all": no point at all may be sent there. That is why one inclusion is free and the other is not.

# On paper
(1) Let $y = f(a)$ with $a \in A$ and $y \notin f[B]$. If $a \in B$, then $y \in f[B]$, a contradiction. So $a \in A \setminus B$. (2) ($\Rightarrow$) Let $f(a) = f(b)$ and suppose $a \ne b$. Then $a \in \{a\} \setminus \{b\}$, so $f(a) \in f[\{a\} \setminus \{b\}] = f[\{a\}] \setminus f[\{b\}]$. But $f(a) = f(b) \in f[\{b\}]$, a contradiction.

($\Leftarrow$) By (1) only $\subseteq$ is missing. Let $y = f(a)$, $a \in A$, $a \notin B$. If $y = f(b)$ with $b \in B$, then $a = b \in B$ by injectivity, a contradiction. So $y \notin f[B]$.
-/
