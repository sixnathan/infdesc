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
needs: injections
goal_form: intro hp hX hY
---

# Intro

A set is *countably infinite* if there is a bijection from $\mathbb{N}$ to it.
-/

/-- Let $p : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ be a bijection (Exercise 6.2.6). If $X$ and $Y$ are countably infinite, then $X \times Y$ is countably infinite. (Book, Exercise 6.2.8) -/
theorem gym_book2_product_countably_infinite {X Y : Type*} (p : ℕ → ℕ × ℕ) :
    Function.Bijective p → (∃ f : ℕ → X, Function.Bijective f) → (∃ g : ℕ → Y, Function.Bijective g) → ∃ h : ℕ → X × Y, Function.Bijective h := by
  hint (hidden := true) "Try `intro hp hX hY`."
  intro hp hX hY
  hint (hidden := true) "Compose $\\mathbb{N} \\to \\mathbb{N} \\times \\mathbb{N} \\to X \\times Y$: apply $p$, then $f$ and $g$ to the two coordinates."
  hint (hidden := true) "Try `obtain ⟨f, hf⟩ := hX`, `obtain ⟨g, hg⟩ := hY`, then `use fun n => (f (p n).1, g (p n).2)` and `constructor`."
  hint (hidden := true) "Injective: `simp at hab` splits the equation of pairs, `hf.1` and `hg.1` cancel `f` and `g`, and `apply hp.1` then `ext` compares coordinates. Surjective: pull back `x`, `y`, then the pair."
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  use fun n => (f (p n).1, g (p n).2)
  constructor
  · intro a b hab
    simp at hab
    obtain ⟨h1, h2⟩ := hab
    have e1 := hf.1 h1
    have e2 := hg.1 h2
    apply hp.1
    ext
    · exact e1
    · exact e2
  · rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := hf.2 x
    obtain ⟨b, hb⟩ := hg.2 y
    obtain ⟨n, hn⟩ := hp.2 (a, b)
    use n
    simp [hn, ha, hb]

/-!
# On paper
Let $f : \mathbb{N} \to X$ and $g : \mathbb{N} \to Y$ be bijections, and define $h(n) = (f(a), g(b))$ where $p(n) = (a, b)$. If $h(n) = h(n')$, then $f$ and $g$ are injective, so $p(n)$ and $p(n')$ have the same coordinates; then $p(n) = p(n')$ and $n = n'$ since $p$ is injective. Given $(x, y) \in X \times Y$, take $a, b$ with $f(a) = x$, $g(b) = y$, and $n$ with $p(n) = (a, b)$; then $h(n) = (x, y)$. So $h$ is a bijection.
-/
