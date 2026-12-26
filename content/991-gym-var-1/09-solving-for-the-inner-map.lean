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
id: gym-var-1.solving-for-the-inner-map
title: "Solving for the inner map"
difficulty: 3
tags: injective choice
family: Factoring through a map
needs: injections
---
-/

/-- Let $f : X \to Y$. Then $f$ is injective if and only if it has this property: for every set $Z$ and every $g : Z \to Y$ all of whose values are values of $f$, there is exactly one $h : Z \to X$ with $f(h(z)) = g(z)$ for all $z \in Z$. -/
theorem gym_var1_inner_map {X Y : Type} (f : X → Y) :
    Function.Injective f ↔
      ∀ (Z : Type) (g : Z → Y), (∀ z, ∃ x, f x = g z) → ∃! h : Z → X, ∀ z, f (h z) = g z := by
  hint (hidden := true) "In which direction do you have to build a function, and in which do you get to choose $Z$ and $g$?"
  hint (hidden := true) "($\\Rightarrow$) For each $z$ choose some $x$ with $f(x) = g(z)$; injectivity says there was only one. ($\\Leftarrow$) Given $f(a) = f(b)$, find a $g$ for which $a$ and $b$ are both solutions."
  hint (hidden := true) "($\\Leftarrow$) Take $Z$ with a single element and $g$ with value $f(a)$. Then the constant functions $a$ and $b$ are both solutions. In Lean: `h Unit (fun _ => f a)`, and `ExistsUnique.unique`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro hf Z g hg
    choose h hh using hg
    use h
    constructor
    · exact hh
    · intro k hk
      funext z
      apply hf
      rw [hk z, hh z]
  · intro h a b hab
    have hex := h Unit (fun _ => f a) (fun _ => ⟨a, rfl⟩)
    have hcon : (fun _ : Unit => a) = (fun _ : Unit => b) := by
      apply hex.unique
      · intro z
        rfl
      · intro z
        exact hab.symm
    exact congrFun hcon ()

/-!
# Conclusion
Turned around: before, $g = h \circ f$ and the outer map was unknown. Now $g = f \circ h$ and the inner map is. The obstacle changes as well: it is no longer whether the value is consistent, but whether there is one at all.

# On paper
($\Rightarrow$) Let $f$ be injective and let $g : Z \to Y$ be such that every $g(z)$ is a value of $f$. For each $z$ choose $h(z) \in X$ with $f(h(z)) = g(z)$. This gives one solution $h$. If $k$ is another, then $f(k(z)) = g(z) = f(h(z))$ for every $z$, so $k(z) = h(z)$ by injectivity. Hence $k = h$.

($\Leftarrow$) Suppose $f$ has the property, and let $f(a) = f(b)$. Let $Z = \{*\}$ and $g(*) = f(a)$. The only value of $g$ is a value of $f$, so there is exactly one $h : Z \to X$ with $f(h(*)) = f(a)$. Both $* \mapsto a$ and $* \mapsto b$ satisfy this, since $f(b) = f(a)$. So they are the same function, and $a = b$. Hence $f$ is injective.
-/
