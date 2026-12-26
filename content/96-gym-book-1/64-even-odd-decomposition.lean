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
id: gym-book-1.even-odd-decomposition
title: "Even plus odd"
difficulty: 3
tags: functions functional-equations uniqueness
needs: functions
---

# Intro

`EvenFun f` means $f(-x) = f(x)$ for all $x$, and `OddFun f` means $f(-x) = -f(x)$ for all $x$. The pair $(g, h)$ is one element `p` of `(ℝ → ℝ) × (ℝ → ℝ)`.
-/

/-- `f` is even: `f (-x) = f x` for all `x`. -/
def EvenFun (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x

/-- `f` is odd: `f (-x) = -f x` for all `x`. -/
def OddFun (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

/-- For every $f : \mathbb{R} \to \mathbb{R}$ there is a unique pair $(g, h)$ with $g$ even, $h$ odd and $f(x) = g(x) + h(x)$ for all $x$. (Book, Exercise 3.E.8) -/
theorem book1_even_odd_decomposition (f : ℝ → ℝ) : ∃! p : (ℝ → ℝ) × (ℝ → ℝ),
    EvenFun p.1 ∧ OddFun p.2 ∧ ∀ x, f x = p.1 x + p.2 x := by
  hint (hidden := true) "Evaluate at $x$ and $-x$: $f(x) = g(x) + h(x)$ and $f(-x) = g(x) - h(x)$. Solve: $g(x) = \\frac{f(x) + f(-x)}{2}$, $h(x) = \\frac{f(x) - f(-x)}{2}$."
  hint (hidden := true) "For uniqueness, restate the hypotheses as `hg' : ∀ x, g (-x) = g x` (by `:= hg`), derive each value with `linarith`, and finish with `Prod.mk.injEq` and `funext`."
  hint (hidden := true) "Try `refine ⟨(fun x ↦ (f x + f (-x)) / 2, fun x ↦ (f x - f (-x)) / 2), ⟨?_, ?_, ?_⟩, ?_⟩`."
  refine ⟨(fun x ↦ (f x + f (-x)) / 2, fun x ↦ (f x - f (-x)) / 2), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    simp only [neg_neg]
    ring
  · intro x
    simp only [neg_neg]
    ring
  · intro x
    ring
  · rintro ⟨g, h⟩ ⟨hg, hh, hf⟩
    have hg' : ∀ x, g (-x) = g x := hg
    have hh' : ∀ x, h (-x) = -h x := hh
    have hgx : ∀ x, g x = (f x + f (-x)) / 2 := by
      intro x
      have h1 := hf x
      have h2 := hf (-x)
      simp only at h1 h2
      rw [hg' x, hh' x] at h2
      linarith
    have hhx : ∀ x, h x = (f x - f (-x)) / 2 := by
      intro x
      have h1 := hf x
      have h2 := hf (-x)
      simp only at h1 h2
      rw [hg' x, hh' x] at h2
      linarith
    rw [Prod.mk.injEq]
    exact ⟨funext hgx, funext hhx⟩

/-!
# On paper
Existence: let $g(x) = \frac{f(x) + f(-x)}{2}$ and $h(x) = \frac{f(x) - f(-x)}{2}$. Replacing $x$ by $-x$ swaps $f(x)$ and $f(-x)$, so $g(-x) = g(x)$ and $h(-x) = -h(x)$; and $g(x) + h(x) = f(x)$.

Uniqueness: if $g$ is even, $h$ odd and $f = g + h$, then for each $x$, $f(x) = g(x) + h(x)$ and $f(-x) = g(-x) + h(-x) = g(x) - h(x)$. Adding and subtracting, $g(x) = \frac{f(x) + f(-x)}{2}$ and $h(x) = \frac{f(x) - f(-x)}{2}$, the functions above.
-/
