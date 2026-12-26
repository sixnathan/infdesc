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
id: gym-logic.injective-iff-cancel
title: Injective means left-cancellable
difficulty: 3
tags: injective composition
needs: injections
---
-/

/-- $f : X \to Y$ is injective if and only if for all $g, h : \mathbb{N} \to X$, $f \circ g = f \circ h$ implies $g = h$. -/
theorem gym_injective_iff_cancel {X Y : Type} (f : X → Y) :
    Function.Injective f ↔ ∀ g h : ℕ → X, f ∘ g = f ∘ h → g = h := by
  hint (hidden := true) "($\\Rightarrow$) Compare $g$ and $h$ value by value. ($\\Leftarrow$) Given $f(a) = f(b)$, cancel $f$ from the constant functions with values $a$ and $b$."
  hint (hidden := true) "`congrFun` turns an equation of functions into an equation of values."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro hf g h hgh
    funext n
    apply hf
    exact congrFun hgh n
  · intro hc a b hab
    have hconst : (fun _ : ℕ => a) = (fun _ : ℕ => b) := by
      apply hc
      funext n
      exact hab
    exact congrFun hconst 0

/-!
# On paper
($\Rightarrow$) Suppose $f$ is injective and $f \circ g = f \circ h$. For each $n$,
$f(g(n)) = f(h(n))$, so $g(n) = h(n)$; hence $g = h$.

($\Leftarrow$) Suppose $f(a) = f(b)$. Let $g$ and $h$ be the constant functions $\mathbb{N} \to X$
with values $a$ and $b$. Then $f \circ g$ and $f \circ h$ are both constant with the same value, so
they are equal, and by hypothesis $g = h$. Evaluating at $0$ gives $a = b$.
-/
