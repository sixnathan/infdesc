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
id: gym-logic.image-preimage-surjective
title: Image of a preimage
difficulty: 2
tags: functions images surjective
needs: injections
goal_form: intro hf B
---
-/

/-- If $f : X \to Y$ is surjective, then $f[f^{-1}[B]] = B$ for every $B \subseteq Y$. -/
theorem gym_image_preimage_surjective {X Y : Type} (f : X → Y) :
    Function.Surjective f → ∀ (B : Set Y), f '' (f ⁻¹' B) = B := by
  hint (hidden := true) "Try `intro hf B`."
  intro hf B
  hint (hidden := true) "$\\subseteq$ holds for every function. For $\\supseteq$, surjectivity writes $y \\in B$ as $f(x)$, and that $x$ lies in $f^{-1}[B]$."
  hint (hidden := true) "Try `ext y`, then `constructor`."
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩

/-!
# On paper
($\subseteq$) If $y = f(x)$ with $x \in f^{-1}[B]$, then $f(x) \in B$, i.e. $y \in B$.

($\supseteq$) Let $y \in B$. By surjectivity $y = f(x)$ for some $x \in X$. Since $f(x) = y \in B$,
$x \in f^{-1}[B]$, so $y = f(x) \in f[f^{-1}[B]]$.
-/
