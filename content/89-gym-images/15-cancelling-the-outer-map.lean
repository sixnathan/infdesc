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
id: gym-images.cancelling-the-outer-map
title: "Cancelling the outer map"
difficulty: 3
tags: functions images composition injective
---
-/

/-- Let $f : X \to Y$ and $g : Y \to Z$. The following are equivalent: (a) for all $A, B \subseteq X$, $(g \circ f)[A] \subseteq (g \circ f)[B]$ implies $f[A] \subseteq f[B]$; (b) for all $a, b \in X$, $g(f(a)) = g(f(b))$ implies $f(a) = f(b)$. -/
theorem gym_images_cancelling_the_outer_map {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    (∀ A B : Set X, (g ∘ f) '' A ⊆ (g ∘ f) '' B → f '' A ⊆ f '' B) ↔
      ∀ a b, g (f a) = g (f b) → f a = f b := by
  hint (hidden := true) "(b) is weaker than \"$g$ is injective\": it only speaks about values of $f$. For (a) $\\Rightarrow$ (b), choose sets."
  hint (hidden := true) "For (b) $\\Rightarrow$ (a): $f(a)$ with $a \\in A$ is sent by $g$ into $(g \\circ f)[B]$. This gives a $b \\in B$. Is it the right one?"
  hint (hidden := true) "Try `constructor`, `intro h a b hab`, then `have hs : (g ∘ f) '' {a} ⊆ (g ∘ f) '' {b} := by …` and `obtain ⟨x, hx, hxa⟩ := h {a} {b} hs ⟨a, rfl, rfl⟩`."
  constructor
  · intro h a b hab
    have hs : (g ∘ f) '' {a} ⊆ (g ∘ f) '' {b} := by
      rintro z ⟨x, hx, rfl⟩
      have hx' : x = a := hx
      rw [hx']
      exact ⟨b, rfl, hab.symm⟩
    obtain ⟨x, hx, hxa⟩ := h {a} {b} hs ⟨a, rfl, rfl⟩
    have hx' : x = b := hx
    rw [← hxa, hx']
  · rintro h A B hAB y ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := hAB ⟨a, ha, rfl⟩
    exact ⟨b, hb, h b a hba⟩

/-!
# Conclusion
A statement about all subsets came down to a statement about pairs of points. The witness changed from $a$ to $b$ on the way.

# On paper
(a) $\Rightarrow$ (b): let $g(f(a)) = g(f(b))$. Then $(g \circ f)[\{a\}] = (g \circ f)[\{b\}]$, so by (a) $f[\{a\}] \subseteq f[\{b\}]$, i.e. $f(a) = f(b)$. (b) $\Rightarrow$ (a): let $(g \circ f)[A] \subseteq (g \circ f)[B]$ and $y = f(a)$, $a \in A$. Then $g(f(a)) \in (g \circ f)[B]$, so $g(f(a)) = g(f(b))$ for some $b \in B$. By (b) $y = f(a) = f(b) \in f[B]$.
-/
