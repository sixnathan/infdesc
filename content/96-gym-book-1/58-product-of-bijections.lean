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
id: gym-book-1.product-of-bijections
title: "Products of bijections"
difficulty: 2
tags: bijective products
needs: injections
goal_form: intro hf hg
---
-/

/-- If $f : X \to A$ and $g : Y \to B$ are bijections, then $(x, y) \mapsto (f(x), g(y))$ is a bijection $X \times Y \to A \times B$. (Book, Exercise 3.2.47) -/
theorem book1_product_of_bijections {X A Y B : Type} (f : X → A) (g : Y → B) :
    Function.Bijective f → Function.Bijective g → Function.Bijective (fun p : X × Y ↦ (f p.1, g p.2)) := by
  hint (hidden := true) "Try `intro hf hg`."
  intro hf hg
  hint (hidden := true) "Injectivity and surjectivity work componentwise. Its inverse is $(a, b) \\mapsto (f^{-1}(a), g^{-1}(b))$."
  hint (hidden := true) "`Prod.mk.injEq` splits an equation of pairs; `hf.1` is injectivity and `hf.2` surjectivity."
  hint (hidden := true) "Try `constructor`, then `rintro ⟨x, y⟩ ⟨x', y'⟩ h`."
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [hf.1 h.1, hg.1 h.2]
  · rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := hf.2 a
    obtain ⟨y, rfl⟩ := hg.2 b
    exact ⟨(x, y), rfl⟩

/-!
# On paper
Call the map $h$. Injective: if $(f(x), g(y)) = (f(x'), g(y'))$, then $f(x) = f(x')$ and $g(y) = g(y')$, so $x = x'$ and $y = y'$. Surjective: given $(a, b)$, choose $x$ with $f(x) = a$ and $y$ with $g(y) = b$; then $h(x, y) = (a, b)$. So $h$ is a bijection, with inverse $(a, b) \mapsto (f^{-1}(a), g^{-1}(b))$.
-/
