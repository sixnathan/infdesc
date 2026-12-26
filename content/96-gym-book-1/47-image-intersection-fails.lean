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
id: gym-book-1.image-intersection-fails
title: "Images do not preserve intersections"
difficulty: 2
tags: functions images counterexample
needs: functions
---
-/

/-- It is not true for all $f : X \to Y$ and $U, V \subseteq X$ that $f[U] \cap f[V] \subseteq f[U \cap V]$. (Book, Exercise 3.1.36(a); here with $X = Y = \mathbb{N}$) -/
theorem book1_image_intersection_fails : ¬ ∀ (f : ℕ → ℕ) (U V : Set ℕ), f '' U ∩ f '' V ⊆ f '' (U ∩ V) := by
  hint (hidden := true) "A constant function sends disjoint sets to the same point. Try $f(n) = 0$, $U = \\{0\\}$, $V = \\{1\\}$."
  hint (hidden := true) "Show `0 ∈ f '' {0} ∩ f '' {1}` with anonymous constructors, then unpack the element of `f '' ({0} ∩ {1})`."
  hint (hidden := true) "Try `intro h`."
  intro h
  have h0 : (0 : ℕ) ∈ (fun _ : ℕ ↦ 0) '' {0} ∩ (fun _ : ℕ ↦ 0) '' {1} :=
    ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩
  obtain ⟨x, ⟨hx0, hx1⟩, -⟩ := h (fun _ ↦ 0) {0} {1} h0
  have h0' : x = 0 := hx0
  have h1' : x = 1 := hx1
  omega

/-!
# On paper
Let $f : \mathbb{N} \to \mathbb{N}$ be constant at $0$, $U = \{0\}$ and $V = \{1\}$. Then $f[U] = f[V] = \{0\}$, so $0 \in f[U] \cap f[V]$. But $U \cap V = \emptyset$, so $f[U \cap V] = \emptyset$ does not contain $0$. Hence the inclusion fails for this $f$, $U$, $V$, and the general statement is false. (It holds when $f$ is injective.)
-/
