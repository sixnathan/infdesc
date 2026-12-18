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
id: gym-images.a-family-through-two-maps
title: "A family through two maps"
difficulty: 2
tags: functions images composition indexed-families
blocked_theorems: Set.image_iUnion Set.image_iUnion₂
disabled_theorems: Set.image_comp
---
-/

/-- For $f : X \to Y$, $g : Y \to Z$ and sets $A_i \subseteq X$ $(i \in I)$: $(g \circ f)\left[\bigcup_i A_i\right] = \bigcup_i g[f[A_i]]$. -/
theorem gym_images_a_family_through_two_maps {X Y Z I : Type} (f : X → Y) (g : Y → Z) (A : I → Set X) :
    (g ∘ f) '' (⋃ i, A i) = ⋃ i, g '' (f '' A i) := by
  hint (hidden := true) "An indexed union is one more \"there is\". Which index works on the other side?"
  hint (hidden := true) "`Set.mem_iUnion.mp h` gives the index and `Set.mem_iUnion.mpr ⟨i, …⟩` takes one."
  hint (hidden := true) "Try `ext z`, `constructor`, `rintro ⟨x, hx, rfl⟩`, `obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx`."
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, ⟨f x, ⟨x, hi, rfl⟩, rfl⟩⟩
  · intro hz
    obtain ⟨i, y, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, rfl⟩

/-!
# Conclusion
Unions and images are both "there is", and two of those can always trade places.

# On paper
($\subseteq$) Let $z = g(f(x))$ with $x \in \bigcup_i A_i$, say $x \in A_j$. Then $z \in g[f[A_j]]$.

($\supseteq$) Let $z \in g[f[A_j]]$ for some $j$. Then $z = g(y)$, $y = f(x)$ with $x \in A_j \subseteq \bigcup_i A_i$. So $z = (g \circ f)(x)$ is in the left side.
-/
