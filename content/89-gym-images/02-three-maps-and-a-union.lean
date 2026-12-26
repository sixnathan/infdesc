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
id: gym-images.three-maps-and-a-union
title: "Three maps and a union"
difficulty: 2
tags: images composition
disabled_theorems: Set.image_comp Set.image_union
needs: functions
---
-/

/-- For $f : X \to Y$, $g : Y \to Z$, $h : Z \to W$ and $A, B \subseteq X$: $(h \circ g \circ f)[A \cup B] = h[g[f[A]]] \cup h[g[f[B]]]$. -/
theorem gym_images_three_maps_and_a_union {X Y Z W : Type} (f : X → Y) (g : Y → Z) (h : Z → W) (A B : Set X) :
    (h ∘ g ∘ f) '' (A ∪ B) = h '' (g '' (f '' A)) ∪ h '' (g '' (f '' B)) := by
  hint (hidden := true) "On the left there is one witness. On the right there are three, one inside another. Name each of them."
  hint (hidden := true) "From a point of $h[g[f[A]]]$ you get $z$, then $y$, then $x$. Only $x$ is needed on the left."
  hint (hidden := true) "Try `ext w`, then `constructor` and `rintro ⟨x, hx | hx, rfl⟩`. For the other direction: `rintro (⟨z, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ | …)`."
  ext w
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · left
      exact ⟨g (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · right
      exact ⟨g (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro (⟨z, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ | ⟨z, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

/-!
# Conclusion
Every image is one "there is". Nested images are nested "there is", and you open them from the outside in.

# On paper
($\subseteq$) Let $w = h(g(f(x)))$ with $x \in A \cup B$. If $x \in A$, then $f(x) \in f[A]$, $g(f(x)) \in g[f[A]]$ and $w \in h[g[f[A]]]$. The case $x \in B$ is the same.

($\supseteq$) Let $w \in h[g[f[A]]]$. Then $w = h(z)$ with $z \in g[f[A]]$, $z = g(y)$ with $y \in f[A]$, and $y = f(x)$ with $x \in A$. So $w = h(g(f(x)))$ with $x \in A \cup B$. The same works for $B$.
-/
