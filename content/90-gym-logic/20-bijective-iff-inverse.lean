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
id: gym-logic.bijective-iff-inverse
title: Bijections are the invertible maps
difficulty: 3
tags: functions bijective inverses choice
---
-/

/-- $f : X \to Y$ is a bijection if and only if there is $g : Y \to X$ with $g \circ f = \mathrm{id}_X$ and $f \circ g = \mathrm{id}_Y$. -/
theorem gym_bijective_iff_inverse {X Y : Type} (f : X → Y) :
    Function.Bijective f ↔ ∃ g : Y → X, g ∘ f = id ∧ f ∘ g = id := by
  hint (hidden := true) "($\\Rightarrow$) Surjectivity gives, for each $y$, some $x$ with $f(x) = y$: choose one and call it $g(y)$. Injectivity then gives $g(f(x)) = x$. ($\\Leftarrow$) A left inverse forces injectivity and a right inverse surjectivity."
  hint (hidden := true) "Try `constructor`, then `rintro ⟨hinj, hsurj⟩`."
  constructor
  · rintro ⟨hinj, hsurj⟩
    hint (hidden := true) "For ($\\Rightarrow$), `choose g hg using hsurj` builds $g$ with `hg : ∀ y, f (g y) = y`."
    choose g hg using hsurj
    refine ⟨g, ?_, ?_⟩
    · funext x
      apply hinj
      exact hg (f x)
    · funext y
      exact hg y
  · rintro ⟨g, hgf, hfg⟩
    constructor
    · intro a b hab
      calc a = g (f a) := (congrFun hgf a).symm
        _ = g (f b) := by rw [hab]
        _ = b := congrFun hgf b
    · intro y
      exact ⟨g y, congrFun hfg y⟩

/-!
# On paper
($\Rightarrow$) Since $f$ is surjective, for each $y \in Y$ we may choose $g(y) \in X$ with
$f(g(y)) = y$; so $f \circ g = \mathrm{id}_Y$. For $x \in X$, $f(g(f(x))) = f(x)$, and injectivity
gives $g(f(x)) = x$; so $g \circ f = \mathrm{id}_X$.

($\Leftarrow$) If $f(a) = f(b)$, then $a = g(f(a)) = g(f(b)) = b$, so $f$ is injective. Each
$y \in Y$ equals $f(g(y))$, so $f$ is surjective.
-/
