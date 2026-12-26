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
id: gym-book-1.injective-unique-preimage
title: "Injective means unique preimages"
difficulty: 2
tags: injective uniqueness
needs: injections
---
-/

/-- $f : X \to Y$ is injective if and only if $\forall y \in f[X], \exists! x \in X, y = f(x)$. (Book, Exercise 3.2.21) -/
theorem book1_injective_unique_preimage {X Y : Type} (f : X → Y) : Function.Injective f ↔ ∀ y ∈ Set.range f, ∃! x, y = f x := by
  hint (hidden := true) "($\\Leftarrow$) If $f(a) = f(b)$, apply the hypothesis to $y = f(a)$: both $a$ and $b$ are preimages, so both equal the unique one."
  hint (hidden := true) "For ($\\Rightarrow$), `rintro hf y ⟨x, rfl⟩` names the preimage."
  hint (hidden := true) "Try `constructor`."
  constructor
  · rintro hf y ⟨x, rfl⟩
    exact ⟨x, rfl, fun x' hx' ↦ hf hx'.symm⟩
  · intro h a b hab
    obtain ⟨x, -, hu⟩ := h (f a) ⟨a, rfl⟩
    rw [hu a rfl, hu b hab]

/-!
# On paper
($\Rightarrow$) Let $y \in f[X]$, say $y = f(x)$. Then $x$ is a preimage, and if also $y = f(x')$, then $f(x') = f(x)$, so $x' = x$ by injectivity.

($\Leftarrow$) Suppose $f(a) = f(b)$. Let $y = f(a) \in f[X]$, with unique preimage $x$. Both $a$ and $b$ are preimages of $y$, so $a = x$ and $b = x$, hence $a = b$.
-/
