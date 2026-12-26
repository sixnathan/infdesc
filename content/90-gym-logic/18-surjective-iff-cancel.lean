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
id: gym-logic.surjective-iff-cancel
title: Surjective means right-cancellable
difficulty: 3
tags: surjective composition
needs: injections
---
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- $f : X \to Y$ is surjective if and only if for all $g, h : Y \to \mathbb{N}$, $g \circ f = h \circ f$ implies $g = h$. -/
theorem gym_surjective_iff_cancel {X Y : Type} (f : X → Y) :
    Function.Surjective f ↔ ∀ g h : Y → ℕ, g ∘ f = h ∘ f → g = h := by
  hint (hidden := true) "($\\Leftarrow$) Find two functions that agree on every value $f(x)$ but differ at any $y$ that is not a value."
  hint (hidden := true) "Take $g = \\chi_{f[X]}$, the characteristic function of the set of values, and $h(y) = 1$."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro hf g h hgh
    funext y
    obtain ⟨x, rfl⟩ := hf y
    show (g ∘ f) x = (h ∘ f) x
    rw [hgh]
  · intro hc y
    have key : χ {y | ∃ x, f x = y} = (fun _ ↦ 1) := by
      apply hc
      funext x
      dsimp
      unfold χ
      have hx : f x ∈ {y | ∃ x, f x = y} := ⟨x, rfl⟩
      rw [ite_eq_left hx]
    have k : χ {y | ∃ x, f x = y} y = 1 := by
      rw [key]
    unfold χ at k
    by_contra hy
    have hy' : y ∉ {y | ∃ x, f x = y} := hy
    rw [ite_eq_right hy'] at k
    norm_num at k

/-!
# On paper
($\Rightarrow$) Suppose $f$ is surjective and $g \circ f = h \circ f$. Each $y \in Y$ is $f(x)$ for
some $x$, so $g(y) = g(f(x)) = h(f(x)) = h(y)$; hence $g = h$.

($\Leftarrow$) Let $g = \chi_{f[X]}$, which is $1$ at the values of $f$ and $0$ elsewhere, and let
$h(y) = 1$ for all $y$. For every $x$, $g(f(x)) = 1 = h(f(x))$, so $g \circ f = h \circ f$, hence
$g = h$. So $g(y) = 1$ for every $y$: every $y$ is a value of $f$, and $f$ is surjective.
-/
