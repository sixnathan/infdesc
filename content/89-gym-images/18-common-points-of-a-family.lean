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
id: gym-images.common-points-of-a-family
title: "Common points of a family"
difficulty: 3
tags: images indexed-families injective
blocked_theorems: Set.image_iInter Set.InjOn.image_iInter_eq Set.image_iInter_subset
needs: injections
goal_form: intro hf A
---
-/

/-- Let $f : X \to Y$ be injective, $i_0 \in I$ and $A_i \subseteq X$ for $i \in I$. Then $f\left[\bigcap_i A_i\right] = \bigcap_i f[A_i]$. -/
theorem gym_images_common_points_of_a_family {X Y I : Type} (i₀ : I) (f : X → Y) :
    Function.Injective f → ∀ (A : I → Set X), (f '' (⋂ i, A i) = ⋂ i, f '' A i) := by
  hint (hidden := true) "Try `intro hf A`."
  intro hf A
  hint (hidden := true) "A point $y$ of the right side has a witness $x_i \\in A_i$ for every $i$, perhaps a different one each time. The left side wants one for all."
  hint (hidden := true) "Take the witness $x_0$ for the index $i_0$. Show that $x_0$ lies in every $A_i$."
  hint (hidden := true) "Try `apply Set.Subset.antisymm`. `Set.mem_iInter.mp h i` uses an intersection at `i`."
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    apply Set.mem_iInter.mpr
    intro i
    exact ⟨x, Set.mem_iInter.mp hx i, rfl⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iInter.mp hy i₀
    use x
    constructor
    · apply Set.mem_iInter.mpr
      intro i
      obtain ⟨x', hx', hxy'⟩ := Set.mem_iInter.mp hy i
      have e : x' = x := hf (hxy'.trans hxy.symm)
      rw [← e]
      exact hx'
    · exact hxy

/-!
# Conclusion
"For every $i$ there is" became "there is, for every $i$". Injectivity is what allows this swap. Without an index $i_0$, for $I = \emptyset$, the law would say $f[X] = Y$.

# On paper
($\subseteq$) If $y = f(x)$ with $x \in A_i$ for all $i$, then $y \in f[A_i]$ for all $i$.

($\supseteq$) Let $y \in f[A_i]$ for all $i$. Choose $x \in A_{i_0}$ with $f(x) = y$. For any $i$ there is $x^\prime \in A_i$ with $f(x^\prime) = y = f(x)$. As $f$ is injective, $x = x^\prime \in A_i$. So $x \in \bigcap_i A_i$ and $y = f(x)$ is in the left side.
-/
