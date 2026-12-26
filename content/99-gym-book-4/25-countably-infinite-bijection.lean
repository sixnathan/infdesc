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
id: gym-book-4.countably-infinite-bijection
title: "Countably infinite sets are in bijection"
difficulty: 1
tags: cardinality countability
needs: cardinality
goal_form: intro hf g hg f' hf' g' hg'
---
-/

/-- Let $X$ and $Y$ be countably infinite: each injects into $\mathbb{N}$ (it is countable), and $\mathbb{N}$ injects into each (it is infinite). Then there is a bijection $X \to Y$. (Book, Exercise 10.E.36) -/
theorem book4_countably_infinite_bijection {α β : Type} (f : α → ℕ) :
    Function.Injective f → ∀ (g : ℕ → α), Function.Injective g → ∀ (f' : β → ℕ), Function.Injective f' → ∀ (g' : ℕ → β), Function.Injective g' → ∃ h : α → β, Function.Bijective h := by
  hint (hidden := true) "Try `intro hf g hg f' hf' g' hg'`."
  intro hf g hg f' hf' g' hg'
  hint (hidden := true) "Cantor–Schröder–Bernstein needs an injection $X \\to Y$ and one $Y \\to X$. Pass through $\\mathbb{N}$."
  hint (hidden := true) "$g' \\circ f : X \\to Y$ and $g \\circ f' : Y \\to X$ are composites of injections."
  hint (hidden := true) "Try `exact Function.Embedding.schroeder_bernstein (Function.Injective.comp hg' hf) (Function.Injective.comp hg hf')`."
  exact Function.Embedding.schroeder_bernstein (Function.Injective.comp hg' hf)
    (Function.Injective.comp hg hf')

/-!
# On paper
Let $f : X \to \mathbb{N}$, $g : \mathbb{N} \to X$, $f' : Y \to \mathbb{N}$ and $g' : \mathbb{N} \to Y$ be injections. A composite of injections is injective, so $g' \circ f : X \to Y$ and $g \circ f' : Y \to X$ are injections. By the Cantor–Schröder–Bernstein theorem there is a bijection $X \to Y$.
-/
