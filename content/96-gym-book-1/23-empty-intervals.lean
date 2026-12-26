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
id: gym-book-1.empty-intervals
title: "Empty intervals"
difficulty: 2
tags: sets intervals
needs: sets numbers
---
-/

/-- Let $a, b \in \mathbb{R}$. Then $[a, b]$ is empty if and only if $a > b$, and $(a, b)$ is empty if and only if $a \ge b$. (Book, Exercise 2.1.23) -/
theorem book1_empty_intervals (a b : ℝ) : (Set.Icc a b = ∅ ↔ a > b) ∧ (Set.Ioo a b = ∅ ↔ a ≥ b) := by
  hint (hidden := true) "For '$\\Rightarrow$', argue by contradiction with a witness: $a \\in [a, b]$ if $a \\le b$, and $\\frac{a+b}{2} \\in (a, b)$ if $a < b$."
  hint (hidden := true) "To show a set is `∅`, use `ext x`; the direction `x ∈ ∅ → …` is `absurd hx (Set.notMem_empty x)`."
  hint (hidden := true) "Try `constructor`, then `constructor` again."
  constructor
  · constructor
    · intro h
      by_contra hab
      push Not at hab
      have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
      rw [h] at ha
      exact ha
    · intro h
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        linarith
      · intro hx
        exact absurd hx (Set.notMem_empty x)
  · constructor
    · intro h
      by_contra hab
      push Not at hab
      have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      rw [h] at hm
      exact hm
    · intro h
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        linarith
      · intro hx
        exact absurd hx (Set.notMem_empty x)

/-!
# On paper
$[a, b]$: if $a \le b$, then $a \in [a, b]$, so it is inhabited. Conversely, if $a > b$, any $x$ with $a \le x \le b$ would give $a \le b$; so $[a, b] = \emptyset$.

$(a, b)$: if $a < b$, then $\frac{a + b}{2} \in (a, b)$. Conversely, if $a \ge b$, any $x$ with $a < x < b$ would give $a < b$; so $(a, b) = \emptyset$.
-/
