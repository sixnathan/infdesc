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
id: gym-book-1.preimage-image-counterexamples
title: "Preimages of images, images of preimages"
difficulty: 2
tags: functions images preimages counterexample
needs: functions
---
-/

/-- Neither '$f^{-1}[f[U]] \subseteq U$ for all $U \subseteq X$' nor '$V \subseteq f[f^{-1}[V]]$ for all $V \subseteq Y$' holds for every $f : X \to Y$. (Book, Exercise 3.E.19(b)(c); here with $X = Y = \mathbb{N}$) -/
theorem book1_preimage_image_counterexamples : ¬ (∀ (f : ℕ → ℕ) (U : Set ℕ), f ⁻¹' (f '' U) ⊆ U) ∧
    ¬ (∀ (f : ℕ → ℕ) (V : Set ℕ), V ⊆ f '' (f ⁻¹' V)) := by
  hint (hidden := true) "Use the constant function $0$ for both. $f^{-1}[f[\\{0\\}]] = \\mathbb{N}$ contains $1$; and $V = \\{1\\}$ has empty preimage."
  hint (hidden := true) "Feed the counterexample to the hypothesis with an explicit membership proof, e.g. `show (1 : ℕ) ∈ (fun _ ↦ 0) ⁻¹' ((fun _ ↦ 0) '' {0}) from ⟨0, rfl, rfl⟩`."
  hint (hidden := true) "Try `constructor`, then `intro h`."
  constructor
  · intro h
    have h1 := h (fun _ ↦ 0) {0} (show (1 : ℕ) ∈ (fun _ ↦ 0) ⁻¹' ((fun _ ↦ 0) '' {0}) from ⟨0, rfl, rfl⟩)
    have h1' : (1 : ℕ) = 0 := h1
    omega
  · intro h
    obtain ⟨x, hx, -⟩ := h (fun _ ↦ 0) {1} (show (1 : ℕ) ∈ ({1} : Set ℕ) from rfl)
    have hx' : (0 : ℕ) = 1 := hx
    omega

/-!
# On paper
Let $f : \mathbb{N} \to \mathbb{N}$ be constant at $0$.

(b) With $U = \{0\}$: $f[U] = \{0\}$ and $f^{-1}[\{0\}] = \mathbb{N}$, which contains $1 \notin U$.

(c) With $V = \{1\}$: no $x$ has $f(x) = 1$, so $f^{-1}[V] = \emptyset$ and $f[f^{-1}[V]] = \emptyset$, which does not contain $1 \in V$.

(The other two inclusions, (a) and (d), always hold.)
-/
