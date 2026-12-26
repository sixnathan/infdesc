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
id: injections.surjective-comp
title: Composing surjections
new_theorems: Function.Surjective.comp
disabled_theorems: Function.Surjective.comp
blocked_theorems: Function.Surjective.of_comp_iff
goal_form: intro hf hg
---

# Intro

Work backwards from an element of `Z`: first through `g`, then through `f`.
-/

/-- If $f$ and $g$ are surjective, so is $g \circ f$. -/
theorem injections_surjective_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf hg`."
  intro hf hg
  hint "Take an arbitrary element of `Z`."
  hint (hidden := true) "Try `intro z`."
  intro z
  hint "Which hypothesis tells you something about `z`?"
  hint (hidden := true) "Surjectivity of `g` gives `y` with `g y = z`."
  hint (hidden := true) "Try `obtain ⟨y, hy⟩ := hg z`."
  obtain ⟨y, hy⟩ := hg z
  hint "Keep working backwards."
  hint (hidden := true) "Surjectivity of `f` gives `x` with `f x = y`."
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := hf y`."
  obtain ⟨x, hx⟩ := hf y
  hint "Which input does `g ∘ f` send to `z`?"
  hint (hidden := true) "Try `use x`."
  use x
  hint "What does `(g ∘ f) x` unfold to?"
  hint (hidden := true) "Unfold `∘`, then rewrite with `hx` and `hy`."
  hint (hidden := true) "Try `dsimp`, then `rw [hx, hy]`."
  dsimp
  rw [hx, hy]

/-!
# On paper

Let $z \in Z$. Since $g$ is surjective, there is $y \in Y$ with $g(y) = z$. Since $f$ is surjective, there is $x \in X$ with $f(x) = y$. Then
$$(g \circ f)(x) = g(f(x)) = g(y) = z.$$
Hence $g \circ f$ is surjective.
-/
