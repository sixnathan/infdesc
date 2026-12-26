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
id: gym-images.every-way-round
title: "When the square is full"
difficulty: 3
tags: images preimages composition
needs: functions
goal_form: intro h
---
-/

/-- Let $f : X \to Y$, $p : X \to Z$, $q : Y \to W$, $g : Z \to W$ with $q \circ f = g \circ p$. Then $p[f^{-1}[B]] = g^{-1}[q[B]]$ for all $B \subseteq Y$ if and only if: whenever $q(y) = g(z)$, there is $x \in X$ with $f(x) = y$ and $p(x) = z$. -/
theorem gym_images_every_way_round {X Y Z W : Type} (f : X → Y) (p : X → Z) (q : Y → W) (g : Z → W) :
    q ∘ f = g ∘ p → ((∀ B : Set Y, p '' (f ⁻¹' B) = g ⁻¹' (q '' B)) ↔
      ∀ y z, q y = g z → ∃ x, f x = y ∧ p x = z) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Unpack both sides of the set equation. The left side says that a certain $x$ exists. The right side says that a certain $y$ exists."
  hint (hidden := true) "For ($\\Rightarrow$) take $B = \\{y\\}$, so that $f(x) \\in B$ says exactly what you need."
  hint (hidden := true) "Try `constructor`, `intro H y z hyz`, `have hz : z ∈ g ⁻¹' (q '' {y}) := ⟨y, rfl, hyz⟩`, `rw [← H] at hz`."
  constructor
  · intro H y z hyz
    have hz : z ∈ g ⁻¹' (q '' {y}) := ⟨y, rfl, hyz⟩
    rw [← H] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    exact ⟨x, hx, hxz⟩
  · intro H B
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, hx, congrFun h x⟩
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨x, rfl, rfl⟩ := H y z hyz
      exact ⟨x, hy, rfl⟩

/-!
# Conclusion
Such a square is called a weak pullback. The inclusion $\subseteq$ needs only that the square commutes.

# On paper
($\Rightarrow$) Let $q(y) = g(z)$. Then $z \in g^{-1}[q[\{y\}]] = p[f^{-1}[\{y\}]]$, so $z = p(x)$ with $f(x) = y$.

($\Leftarrow$) ($\subseteq$) If $z = p(x)$ with $f(x) \in B$, then $g(z) = q(f(x)) \in q[B]$.

($\supseteq$) Let $g(z) = q(y)$ with $y \in B$. Choose $x$ with $f(x) = y$ and $p(x) = z$. Then $f(x) \in B$, so $z \in p[f^{-1}[B]]$.
-/
