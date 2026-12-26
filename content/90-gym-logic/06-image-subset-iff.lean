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
id: gym-logic.image-subset-iff
title: Images and preimages are adjoint
difficulty: 1
tags: functions images
disabled_tactics: simp norm_num
needs: functions
---
-/

/-- For $f : X \to Y$, $A \subseteq X$ and $B \subseteq Y$: $f[A] \subseteq B$ if and only if $A \subseteq f^{-1}[B]$. -/
theorem gym_image_subset_iff {X Y : Type} (f : X → Y) (A : Set X) (B : Set Y) :
    f '' A ⊆ B ↔ A ⊆ f ⁻¹' B := by
  hint (hidden := true) "Both sides say: for every $x \\in A$, $f(x) \\in B$. Unfold each direction to that."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h y ⟨x, hx, rfl⟩
    exact h hx

/-!
# On paper
($\Rightarrow$) Let $x \in A$. Then $f(x) \in f[A] \subseteq B$, so $x \in f^{-1}[B]$.

($\Leftarrow$) Let $y \in f[A]$, say $y = f(x)$ with $x \in A$. Then $x \in f^{-1}[B]$, i.e.
$f(x) \in B$, so $y \in B$.
-/
