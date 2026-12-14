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
id: gym-book-2.product-countably-infinite
title: Products of countably infinite sets
difficulty: 2
tags: countability bijections
---

# Intro

A set is *countably infinite* if there is a bijection from $\mathbb{N}$ to it. `Nat.pairEquiv : ℕ × ℕ ≃ ℕ` is a bijection (Cantor's pairing); `Nat.pairEquiv.symm.bijective` says its inverse is bijective.
-/

/-- If $X$ and $Y$ are countably infinite, then $X \times Y$ is countably infinite. (Book, Exercise 6.2.8) -/
theorem gym_book2_product_countably_infinite {X Y : Type*}
    (hX : ∃ f : ℕ → X, Function.Bijective f) (hY : ∃ g : ℕ → Y, Function.Bijective g) :
    ∃ h : ℕ → X × Y, Function.Bijective h := by
  hint (hidden := true) "Compose $\\mathbb{N} \\to \\mathbb{N} \\times \\mathbb{N} \\to X \\times Y$: unpair, then apply $f$ and $g$ to the two coordinates."
  hint (hidden := true) "`Function.Bijective.prodMap hf hg` is the bijection `Prod.map f g`; compose bijections with `.comp`."
  hint (hidden := true) "Try `obtain ⟨f, hf⟩ := hX` and `obtain ⟨g, hg⟩ := hY`."
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  exact ⟨Prod.map f g ∘ Nat.pairEquiv.symm, (hf.prodMap hg).comp Nat.pairEquiv.symm.bijective⟩

/-!
# On paper
Let $f : \mathbb{N} \to X$ and $g : \mathbb{N} \to Y$ be bijections. Then $(a, b) \mapsto (f(a), g(b))$ is a bijection $\mathbb{N} \times \mathbb{N} \to X \times Y$, with inverse $(x, y) \mapsto (f^{-1}(x), g^{-1}(y))$. Composing with a bijection $\mathbb{N} \to \mathbb{N} \times \mathbb{N}$ (for instance the inverse of the pairing of Exercise 6.2.6) gives a bijection $\mathbb{N} \to X \times Y$.
-/
