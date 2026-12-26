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
id: gym-book-1.inverse-of-composite
title: "The inverse of a composite"
difficulty: 1
tags: composition inverses
needs: functions
goal_form: intro hf hg
---
-/

/-- If $f'$ is an inverse of $f : X \to Y$ and $g'$ is an inverse of $g : Y \to Z$, then $f' \circ g'$ is an inverse of $g \circ f$: $(g \circ f)^{-1} = f^{-1} \circ g^{-1}$. (Book, Exercise 3.2.46) -/
theorem book1_inverse_of_composite {X Y Z : Type} (f : X → Y) (g : Y → Z) (f' : Y → X) (g' : Z → Y) :
    f' ∘ f = id ∧ f ∘ f' = id → g' ∘ g = id ∧ g ∘ g' = id → (f' ∘ g') ∘ (g ∘ f) = id ∧ (g ∘ f) ∘ (f' ∘ g') = id := by
  hint (hidden := true) "Try `intro hf hg`."
  intro hf hg
  hint (hidden := true) "Inner functions cancel first: $f'(g'(g(f(x)))) = f'(f(x)) = x$, and symmetrically."
  hint (hidden := true) "Take values of the hypotheses with `congrFun`, e.g. `congrFun hg.1 (f x)`, and rewrite."
  hint (hidden := true) "Try `constructor`, then `funext x`."
  constructor
  · funext x
    have h1 := congrFun hg.1 (f x)
    have h2 := congrFun hf.1 x
    simp only [Function.comp_apply, id] at h1 h2 ⊢
    rw [h1, h2]
  · funext z
    have h1 := congrFun hf.2 (g' z)
    have h2 := congrFun hg.2 z
    simp only [Function.comp_apply, id] at h1 h2 ⊢
    rw [h1, h2]

/-!
# On paper
For $x \in X$: $f'(g'(g(f(x)))) = f'(f(x)) = x$, using $g' \circ g = \mathrm{id}_Y$ and then $f' \circ f = \mathrm{id}_X$. For $z \in Z$: $g(f(f'(g'(z)))) = g(g'(z)) = z$, using $f \circ f' = \mathrm{id}_Y$ and then $g \circ g' = \mathrm{id}_Z$. So $f' \circ g'$ is a two-sided inverse of $g \circ f$; in particular $g \circ f$ is a bijection. Note the order is reversed, like taking off shoes and socks.
-/
