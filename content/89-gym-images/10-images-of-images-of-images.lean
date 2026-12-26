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
id: gym-images.images-of-images-of-images
title: "Images of images of images"
difficulty: 2
tags: images iteration induction
needs: functions peano
goal_form: intro h0 hS n
---
-/

/-- Let $f : X \to X$, $S_0 = X$ and $S_{n+1} = f[S_n]$. Then $S_{n+1} \subseteq S_n$ for all $n \in \mathbb{N}$. -/
theorem gym_images_images_of_images_of_images {X : Type} (f : X → X) (S : ℕ → Set X) :
    S 0 = Set.univ → (∀ n, S (n + 1) = f '' S n) → ∀ n : ℕ, S (n + 1) ⊆ S n := by
  hint (hidden := true) "Try `intro h0 hS n`."
  intro h0 hS n
  hint (hidden := true) "Induct on $n$. The case $n = 0$ is about all of $X$."
  hint (hidden := true) "In the step, a point of $S_{k+2}$ is $f(x)$ with $x \\in S_{k+1}$. Where does the hypothesis put $x$?"
  hint (hidden := true) "Try `induction n with`. In the step: `intro y hy`, `rw [hS (k + 1)] at hy`, `rw [hS k]`."
  induction n with
  | zero =>
    intro y _
    rw [h0]
    exact Set.mem_univ y
  | succ k ih =>
    intro y hy
    rw [hS (k + 1)] at hy
    rw [hS k]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ih hx, hxy⟩

/-!
# Conclusion
Nothing was assumed about $f$. All that is used is that images keep inclusions.

# On paper
Induction on $n$. $S_1 \subseteq X = S_0$. Suppose $S_{k+1} \subseteq S_k$, and let $y \in S_{k+2} = f[S_{k+1}]$. Then $y = f(x)$ with $x \in S_{k+1} \subseteq S_k$, so $y \in f[S_k] = S_{k+1}$.
-/
