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
id: gym-logic.image-inter-injective
title: Images of intersections
difficulty: 2
tags: functions images injective
needs: injections
goal_form: intro hf A B
---
-/

/-- If $f : X \to Y$ is injective, then $f[A \cap B] = f[A] \cap f[B]$ for all $A, B \subseteq X$. -/
theorem gym_image_inter_injective {X Y : Type} (f : X → Y) :
    Function.Injective f → ∀ (A B : Set X), f '' (A ∩ B) = f '' A ∩ f '' B := by
  hint (hidden := true) "Try `intro hf A B`."
  intro hf A B
  hint (hidden := true) "$\\subseteq$ holds for every function. For $\\supseteq$, $y = f(a) = f(b)$ with $a \\in A$, $b \\in B$; injectivity makes $a = b$."
  hint (hidden := true) "Try `ext y`, then `constructor`."
  ext y
  constructor
  · rintro ⟨x, ⟨hA, hB⟩, rfl⟩
    exact ⟨⟨x, hA, rfl⟩, ⟨x, hB, rfl⟩⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have h : b = a := hf hab
    rw [h] at hb
    exact ⟨a, ⟨ha, hb⟩, rfl⟩

/-!
# On paper
($\subseteq$) If $y = f(x)$ with $x \in A \cap B$, then $y \in f[A]$ and $y \in f[B]$.

($\supseteq$) Let $y \in f[A] \cap f[B]$: $y = f(a)$ with $a \in A$ and $y = f(b)$ with $b \in B$.
Then $f(a) = f(b)$, so $a = b$ by injectivity. Thus $a \in A \cap B$ and $y = f(a) \in f[A \cap B]$.

Without injectivity this fails: for the constant map on $\{0, 1\}$, $f[\{0\} \cap \{1\}] = \emptyset$
but $f[\{0\}] \cap f[\{1\}]$ is not empty.
-/
