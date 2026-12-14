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
id: gym-book-3.surjective-image-finite
title: "Surjective images of finite sets"
difficulty: 1
tags: combinatorics finite-sets functions
---
-/

/-- Always, sometimes or never: if $X$ is finite and $f : X \to Y$ is a surjection, then $Y$ is finite. Always. (Book, Exercise 8.E.32) -/
theorem book3_surjective_image_finite (X Y : Type) [Finite X] (f : X → Y) (hf : Function.Surjective f) :
    Finite Y := by
  hint (hidden := true) "A surjection has a right inverse $g : Y \\to X$, which is injective, so $|Y| \\leq |X|$."
  hint (hidden := true) "`Finite.of_surjective f hf`."
  hint (hidden := true) "Try `exact Finite.of_surjective f hf`."
  exact Finite.of_surjective f hf

/-!
# On paper
For each $y \in Y$ choose $g(y) \in X$ with $f(g(y)) = y$, possible as $f$ is surjective. If $g(y) = g(y')$ then
$y = f(g(y)) = f(g(y')) = y'$, so $g : Y \to X$ is injective. An injection into a finite set has finite domain, so $Y$ is finite.
-/
