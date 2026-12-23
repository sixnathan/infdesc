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
id: functions.image-preimage
title: Image of a preimage
new_theorems: Set.image_preimage_subset
disabled_theorems: Set.image_preimage_subset
disabled_tactics: simp norm_num
blocked_theorems: Set.image_subset_iff Set.MapsTo.image_subset Set.mapsTo_iff_image_subset
---

# Intro

$f^{-1}[B]$ is the set of inputs $x$ with $f(x) \in B$. Applying $f$ to all of them gives
$f[f^{-1}[B]]$, a set of outputs. Every one of these outputs is in $B$.

You may not get all of $B$ back. Take $f(x) = x^2$ on $\mathbb{R}$ and $B = \{-1, 4\}$. Then
$f^{-1}[B] = \{-2, 2\}$ and $f[\{-2, 2\}] = \{4\}$: the $-1$ is lost, since no real number
squares to $-1$.
-/

/-- $f[f^{-1}[B]] \subseteq B$. -/
theorem functions_image_preimage {X Y : Type} (f : X → Y) (B : Set Y) : f '' (f ⁻¹' B) ⊆ B := by
  hint "Take an element of the image. What do you know about it?"
  hint (hidden := true) "Unpack it, with `rfl` for the equation."
  hint (hidden := true) "Try `rintro y ⟨x, hx, rfl⟩`."
  rintro y ⟨x, hx, rfl⟩
  hint "What does `hx` mean, by definition?"
  hint (hidden := true) "`hx : x ∈ f ⁻¹' B` means `f x ∈ B`."
  hint (hidden := true) "Try `exact hx`."
  exact hx

/-!
# Conclusion

`exact hx` works because Lean sees through definitions. `change f x ∈ B at hx` would only make
that visible.

# On paper

Let $y \in f[f^{-1}[B]]$. Then $y = f(x)$ for some $x \in f^{-1}[B]$. By the definition of preimage, $x \in f^{-1}[B]$ means $f(x) \in B$, that is, $y \in B$. Hence $f[f^{-1}[B]] \subseteq B$.
-/
