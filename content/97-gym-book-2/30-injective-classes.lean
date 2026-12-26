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
id: gym-book-2.injective-classes
title: Injective means singleton classes
difficulty: 2
tags: injective equivalence-relations
needs: injections
---
-/

/-- Let $f : X \to Y$, and $a \sim_f b \iff f(a) = f(b)$. Then $f$ is injective if and only if every $\sim_f$-class $[a] = \{x \mid f(a) = f(x)\}$ has a unique element. (Book, Exercise 5.2.16) -/
theorem gym_book2_injective_classes {X Y : Type*} (f : X → Y) :
    Function.Injective f ↔ ∀ a : X, ∃! x, f a = f x := by
  hint (hidden := true) "The class of $a$ always contains $a$ itself."
  hint (hidden := true) "For `←`: given `f x = f y`, both `x` and `y` lie in the class of `y`, which has only one element."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro hf a
    exact ⟨a, rfl, fun x hx => (hf hx).symm⟩
  · intro h x y hxy
    obtain ⟨c, -, hc⟩ := h y
    rw [hc x hxy.symm, hc y rfl]

/-!
# On paper
($\Rightarrow$) Let $a \in X$. Then $a \in [a]$, and if $x \in [a]$ then $f(x) = f(a)$, so $x = a$ by injectivity; so $[a] = \{a\}$. ($\Leftarrow$) Suppose $f(x) = f(y)$. Then $x$ and $y$ both lie in $[y]$, which has a unique element, so $x = y$.
-/
