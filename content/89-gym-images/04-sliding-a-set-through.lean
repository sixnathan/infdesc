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
id: gym-images.sliding-a-set-through
title: "Sliding a set through"
difficulty: 1
tags: functions images preimages
blocked_theorems: Set.image_inter_preimage Set.image_preimage_inter
needs: functions
---
-/

/-- For $f : X \to Y$, $A \subseteq X$ and $B \subseteq Y$: $f[A \cap f^{-1}[B]] = f[A] \cap B$. -/
theorem gym_images_sliding_a_set_through {X Y : Type} (f : X → Y) (A : Set X) (B : Set Y) :
    f '' (A ∩ f ⁻¹' B) = f '' A ∩ B := by
  hint (hidden := true) "No assumption on $f$ is needed, although $f[A \\cap C] = f[A] \\cap f[C]$ can fail. What is different here?"
  hint (hidden := true) "Only one witness appears on the right: $B$ is not an image. So there is no second point that could disagree with the first."
  hint (hidden := true) "Try `ext y`, `constructor`, `rintro ⟨x, ⟨hA, hB⟩, rfl⟩`."
  ext y
  constructor
  · rintro ⟨x, ⟨hA, hB⟩, rfl⟩
    exact ⟨⟨x, hA, rfl⟩, hB⟩
  · rintro ⟨⟨x, hA, rfl⟩, hB⟩
    exact ⟨x, ⟨hA, hB⟩, rfl⟩

/-!
# Conclusion
Images and intersections do not get along, but images and intersections *with a preimage* do.

# On paper
($\subseteq$) Let $y = f(x)$ with $x \in A$ and $f(x) \in B$. Then $y \in f[A]$ and $y \in B$.

($\supseteq$) Let $y \in f[A] \cap B$, say $y = f(x)$ with $x \in A$. Since $f(x) = y \in B$, also $x \in f^{-1}[B]$. So $y \in f[A \cap f^{-1}[B]]$.
-/
