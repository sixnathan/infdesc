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
id: gym-var-2.nowhere-lower
title: Flat or not the lowest
difficulty: 2
family: Descent
tags: well-ordering relations
needs: sets strong-induction
goal_form: intro hW hX hf
---

# Intro

$N(x, y)$ means "there is a step from $x$ to $y$"; $<$ is any relation on $W$. Nothing else is assumed about them.
-/

/-- Let $N$ be a relation on a set $X$, let $W$ be a set with a relation $<$, and let $f : X \to W$. Suppose
(1) every nonempty $T \subseteq W$ has an element $m$ with no $t \in T$ satisfying $t < m$;
(2) a nonempty $S \subseteq X$ such that $x \in S$ and $N(x, y)$ imply $y \in S$ is all of $X$;
(3) for each $x \in X$, either $f(y) = f(x)$ whenever $N(x, y)$, or $f(y) < f(x)$ for some $y \in X$.
Then $f$ is constant. -/
theorem gym_var2_nowhere_lower {X W : Type*} [LT W] (N : X → X → Prop) (f : X → W) :
    (∀ T : Set W, T.Nonempty → ∃ m ∈ T, ∀ t ∈ T, ¬ t < m) → (∀ S : Set X, S.Nonempty → (∀ x ∈ S, ∀ y, N x y → y ∈ S) → ∀ x, x ∈ S) → (∀ x, (∀ y, N x y → f y = f x) ∨ ∃ y, f y < f x) → ∀ x y, f x = f y := by
  hint (hidden := true) "Try `intro hW hX hf`."
  intro hW hX hf
  hint (hidden := true) "Hypotheses (1) and (2) are about all subsets. Which subset of W, and which subset of X, would be useful?"
  hint (hidden := true) "Apply (1) to the set of values of f, to get a value m = f(a) with nothing below it. What does (3) say at a point with value m?"
  hint (hidden := true) "Apply (2) to S = {x | f x = m}."
  hint (hidden := true) "Try `intro x y`, then `obtain ⟨m, ⟨a, rfl⟩, hm⟩ := hW (Set.range f) ⟨f x, x, rfl⟩`."
  intro x y
  obtain ⟨m, ⟨a, rfl⟩, hm⟩ := hW (Set.range f) ⟨f x, x, rfl⟩
  have all : ∀ z, z ∈ {z | f z = f a} := by
    apply hX
    · exact ⟨a, rfl⟩
    · intro z hz w hzw
      have hz' : f z = f a := hz
      rcases hf z with h | ⟨u, hu⟩
      · exact (h w hzw).trans hz'
      · rw [hz'] at hu
        exact absurd hu (hm (f u) ⟨u, rfl⟩)
  have hx : f x = f a := all x
  have hy : f y = f a := all y
  rw [hx, hy]

/-!
# Conclusion
The grid, the number four and even $\mathbb{N}$ were decoration. What the argument uses: values that cannot go down forever, and a space where steps reach everything. The grid is the case where $N$ joins neighbouring points.

# On paper
If $X$ is empty there is nothing to prove. Otherwise the set $T = \{f(x) \mid x \in X\}$ is nonempty, so by (1) there is $a \in X$ such that no value of $f$ is $< f(a)$. Put $m = f(a)$ and
$$S = \{x \in X \mid f(x) = m\}.$$
$S$ is nonempty since $a \in S$. Let $x \in S$ and $N(x, y)$. By (3), either $f(y) = f(x) = m$, so $y \in S$; or there is some $u$ with $f(u) < f(x) = m$, which is impossible by the choice of $m$. So $S$ is closed under steps, and by (2), $S = X$. Hence $f(x) = m$ for all $x$, and $f$ is constant.

The grid problem: if $f(x)$ is the average of the neighbouring values and they are not all equal to $f(x)$, then one of them is smaller, so (3) holds.
-/
