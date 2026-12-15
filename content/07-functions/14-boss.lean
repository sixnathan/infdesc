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
id: functions.boss
title: "Image of a composite"
new_theorems: Set.image_comp
disabled_theorems: Set.image_comp
disabled_tactics: simp
blocked_theorems: Set.image_image
---

# Intro

Pushing `A` along `g ∘ f` is the same as pushing it along `f`, then along `g`.
-/

/-- $(g \circ f)[A] = g[f[A]]$. -/
theorem functions_image_composite {X Y Z : Type} (f : X → Y) (g : Y → Z) (A : Set X) :
    (g ∘ f) '' A = g '' (f '' A) := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext z`, then `constructor`."
  ext z
  constructor
  · hint "What do you know about an element of an image?"
    hint (hidden := true) "Unpack it with `rintro`, using `rfl` for the equation."
    hint (hidden := true) "Try `rintro ⟨x, hx, rfl⟩`."
    rintro ⟨x, hx, rfl⟩
    hint "Which element of `f '' A` does `g` send to `g (f x)`?"
    hint (hidden := true) "`f x`, and `⟨x, hx, rfl⟩` puts it in `f '' A`."
    hint (hidden := true) "Try `exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩`."
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · hint "An element of an image of an image. How much to unpack?"
    hint (hidden := true) "Unpack twice, with nested brackets."
    hint (hidden := true) "Try `rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩`."
    rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    hint "Which witness? What is `(g ∘ f) x` by definition?"
    hint (hidden := true) "Try `exact ⟨x, hx, rfl⟩`."
    exact ⟨x, hx, rfl⟩

/-!
# On paper

We prove both containments.

($\subseteq$) Let $z \in (g \circ f)[A]$, so $z = (g \circ f)(x) = g(f(x))$ for some $x \in A$. Then $f(x) \in f[A]$, so $z$ is the image under $g$ of an element of $f[A]$, that is, $z \in g[f[A]]$.

($\supseteq$) Let $z \in g[f[A]]$. Then $z = g(y)$ for some $y \in f[A]$, and $y = f(x)$ for some $x \in A$. So $z = g(f(x)) = (g \circ f)(x)$ with $x \in A$, and $z \in (g \circ f)[A]$.
-/
