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
id: gym-var-1.same-information
title: "Two ways to carry the same information"
difficulty: 3
tags: bijective surjective counterexample
family: Factoring through a map
needs: injections
---
-/

/-- Let $f : X \to Y$ and $g : X \to Z$ be functions that identify the same points: $f(a) = f(b) \iff g(a) = g(b)$ for all $a, b \in X$. (1) If $f$ and $g$ are surjective, there is a bijection $h : Y \to Z$ with $g(x) = h(f(x))$ for all $x$. (2) This can fail without surjectivity, even if $X = Y = Z = \mathbb{N}$. -/
theorem gym_var1_same_information :
    (∀ (X Y Z : Type) (f : X → Y) (g : X → Z), Function.Surjective f → Function.Surjective g →
      (∀ a b, f a = f b ↔ g a = g b) → ∃ h : Y → Z, Function.Bijective h ∧ ∀ x, g x = h (f x)) ∧
    ¬ ∀ f g : ℕ → ℕ, (∀ a b, f a = f b ↔ g a = g b) →
      ∃ h : ℕ → ℕ, Function.Bijective h ∧ ∀ x, g x = h (f x) := by
  hint (hidden := true) "(1) How would you find $h(y)$ if all you can do is apply $f$ and $g$ to points of $X$? (2) Which simplest $f$ makes $g = h \\circ f$ say what $h$ is?"
  hint (hidden := true) "(1) Choose for each $y$ a point $s(y)$ with $f(s(y)) = y$ and let $h(y) = g(s(y))$. (2) If $f$ is the identity, then $h = g$."
  hint (hidden := true) "(2) So $g$ must be injective (to identify the same points as the identity) but not bijective: $g(n) = n + 1$."
  hint (hidden := true) "Try `constructor`, then `intro X Y Z f g hf hg hfg` and `choose s hs using hf`."
  constructor
  · intro X Y Z f g hf hg hfg
    choose s hs using hf
    have key : ∀ x, g x = g (s (f x)) := by
      intro x
      apply (hfg x (s (f x))).mp
      rw [hs]
    use fun y => g (s y)
    refine ⟨⟨?_, ?_⟩, key⟩
    · intro y y' h
      have h' := (hfg (s y) (s y')).mpr h
      rw [hs, hs] at h'
      exact h'
    · intro z
      obtain ⟨x, hx⟩ := hg z
      use f x
      rw [← hx]
      exact (key x).symm
  · intro H
    obtain ⟨h, ⟨_, hsurj⟩, hh⟩ := H (fun n => n) (fun n => n + 1) (by intro a b; omega)
    obtain ⟨n, hn⟩ := hsurj 0
    have h1 : n + 1 = h n := hh n
    omega

/-!
# Conclusion
Existence of $h$ only needed "same $f$-value, same $g$-value". The converse makes $h$ injective on the values of $f$; but outside them nothing is known. Surjectivity removes the outside, and (2) shows that it is needed.

# On paper
(1) For each $y \in Y$ choose $s(y) \in X$ with $f(s(y)) = y$, and let $h(y) = g(s(y))$.

For $x \in X$ we have $f(s(f(x))) = f(x)$, so $g(s(f(x))) = g(x)$, that is, $h(f(x)) = g(x)$.

Injective: if $g(s(y)) = g(s(y'))$, then $f(s(y)) = f(s(y'))$, that is, $y = y'$.

Surjective: if $z \in Z$, then $z = g(x)$ for some $x$, so $z = h(f(x))$.

(2) Let $f(n) = n$ and $g(n) = n+1$ on $\mathbb{N}$. Both are injective, so $f(a) = f(b)$ and $g(a) = g(b)$ are both equivalent to $a = b$. If $g = h \circ f$, then $h(n) = h(f(n)) = g(n) = n+1$ for every $n$, so $0$ is not a value of $h$ and $h$ is not a bijection.
-/
