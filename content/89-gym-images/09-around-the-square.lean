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
id: gym-images.around-the-square
title: "Around the square"
difficulty: 2
tags: images preimages composition
needs: functions
goal_form: intro h B
---
-/

/-- Let $f : X \to Y$, $p : X \to Z$, $q : Y \to W$, $g : Z \to W$ with $q \circ f = g \circ p$. Then $p[f^{-1}[B]] \subseteq g^{-1}[q[B]]$ for every $B \subseteq Y$. -/
theorem gym_images_around_the_square {X Y Z W : Type} (f : X → Y) (p : X → Z) (q : Y → W) (g : Z → W) :
    q ∘ f = g ∘ p → ∀ (B : Set Y), p '' (f ⁻¹' B) ⊆ g ⁻¹' (q '' B) := by
  hint (hidden := true) "Try `intro h B`."
  intro h B
  hint (hidden := true) "Draw the four sets as a square. Follow one point of $f^{-1}[B]$ along both ways to $W$."
  hint (hidden := true) "For $z = p(x)$ you need a point of $B$ that $q$ sends to $g(p(x))$. You have only one candidate."
  hint (hidden := true) "Try `rintro z ⟨x, hx, rfl⟩`, then `exact ⟨f x, hx, …⟩` with `congrFun h x`."
  rintro z ⟨x, hx, rfl⟩
  exact ⟨f x, hx, congrFun h x⟩

/-!
# Conclusion
The equation $q \circ f = g \circ p$ says that both ways around agree at each point.

# On paper
Let $z \in p[f^{-1}[B]]$, so $z = p(x)$ with $f(x) \in B$. Then $g(z) = g(p(x)) = q(f(x))$, and $f(x) \in B$, so $g(z) \in q[B]$. That is, $z \in g^{-1}[q[B]]$.
-/
